(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

(* The randomized wrapper calls deterministic encapsulation with the RNG
   output. depth is its stack bound below the aligned callee SP. It may
   read the public key, the secret message, its outputs and stack, the
   external code/data region, the two libc slots and the two rodata tables.
   Only the public key can influence its data-dependent control flow. *)

let rv32_enc_derand_image_definition image guarded name =
  let abstract =
 `rv32_enc_derand_full_contract params k entry pksize ctsize depth (mf:int32) (mc:int32) (mr:int32) ea el ev <=>
    ?de. !e ct ss pk ek coins m pc sp ra.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
      STACK_OK (sp:int32) /\ LENGTH ek = pksize /\ LENGTH m = 32 /\
      nonoverlapping (pk,pksize) (word pc,libmlkem_size) /\
      (mlkem_ek_check params ek ==> !i j. i < k /\ j < k ==> mlkem_samplentt_terminates
        (APPEND (mlkem_slice (384*k) 32 ek) [word j; word i])) /\
      PAIRWISE nonoverlapping [ct,ctsize; ss,32; word_sub sp (word depth),depth] /\
      ALLPAIRS nonoverlapping [ct,ctsize; ss,32; word_sub sp (word depth),depth]
                              [pk,pksize; coins,32; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
              (MLKEM_IMAGE pc (val mc) (val mf) (val mr)) /\
             read PC s = word(pc + entry) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [ct; ss; pk; coins] s /\
             read (memory :> bytes(pk,pksize)) s = num_of_bytelist ek /\
             read (memory :> bytes(coins,32)) s = num_of_bytelist m /\
             read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\
             C_RETURN s = (if mlkem_ek_check params ek then word 0 else word 0xfffffffc) /\
             (mlkem_ek_check params ek ==>
               read (memory :> bytes(ss,32)) s = num_of_bytelist(FST(mlkem_encaps_internal params ek m)) /\
               read (memory :> bytes(ct,ctsize)) s = num_of_bytelist(SND(mlkem_encaps_internal params ek m))) /\
             (?e2. read events s = APPEND e2 e /\ e2 = de ct ss pk coins ek pc sp ra /\
                   memaccess_inbounds e2
                     [pk,pksize; coins,32; ct,ctsize; ss,32; word_sub sp (word depth),depth;
                      word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el;
                      word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + rodata_mlk_zetas),256]
                     [ct,ctsize; ss,32; word_sub sp (word depth),depth]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(ct,ctsize); memory :> bytes(ss,32);
                    memory :> bytes(word_sub sp (word depth),depth)])` in
  let lhs,body = dest_eq abstract in
  let fn,args = strip_comb lhs in
  let symbol = try mk_mconst(name,type_of fn)
               with Failure _ -> mk_var(name,type_of fn) in
  let ok = if guarded then
    `\sp:int32. (k = 3 \/ k = 4) ==> nonoverlapping (word 0,1) (word_sub sp (word depth),depth)`
    else `\sp:int32. T` in
  new_definition(mk_eq(list_mk_comb(symbol,args),
    rhs(concl(REWRITE_CONV[](vsubst[ok,`STACK_OK:int32->bool`; image,mk_var("MLKEM_IMAGE",type_of image)] body)))));;

let rv32_random_enc_image_stmt image contract wipe guarded variant k pksize ctsize =
  let ok = if guarded && k >= 3 then
    `\stackpointer:int32. nonoverlapping (word 0,1)
      (word_sub stackpointer (word(depth+80)),depth+80)` else `\sp:int32. T` in
  let symbol = "mlkem" ^ string_of_int variant in
  let stmt = vsubst [image,mk_var("MLKEM_IMAGE",type_of image);
          contract,mk_var("DERAND",type_of contract); parse_term symbol,`params:num#num#num#num#num`;
          mk_small_numeral k,`k:num`; mk_small_numeral pksize,`pksize:num`;
          mk_small_numeral ctsize,`ctsize:num`;
          mk_small_numeral(layout (symbol ^ "_enc_derand")),`callee:num`;
          mk_small_numeral(layout (symbol ^ "_enc")),`entry:num`]
  `!depth (mf:int32) (mc:int32) (mr:int32) ea el ev.
      DERAND params k (callee:num) pksize ctsize depth mf mc mr ea el ev /\
      randombytes_safety_contract mr ea el ev
      ==> ?trace. !e ct ss pk ek pc stackpointer ra buf.
       aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 4 mr /\
       word_and (word_sub stackpointer (word 64)) (word 4294967264) = buf /\
       OK depth stackpointer /\ LENGTH ek = pksize /\
       nonoverlapping (pk,pksize) (word pc,libmlkem_size) /\
       (mlkem_ek_check params ek ==> !i j. i < k /\ j < k ==> mlkem_samplentt_terminates
          (APPEND (mlkem_slice (384*k) 32 ek) [word j; word i])) /\
       PAIRWISE nonoverlapping [ct,ctsize; ss,32; pk,pksize; buf,32;
         word_sub stackpointer (word 20),20; word_sub buf (word depth),depth] /\
       ALLPAIRS nonoverlapping [ct,ctsize; ss,32; buf,32; word_sub stackpointer (word 20),20;
                                word_sub buf (word depth),depth] [word pc,libmlkem_size; ea,el]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (MLKEM_IMAGE pc (val mc) (val mf) (val mr)) /\
             read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [ct; ss; pk] s /\ read (memory :> bytes(ea,el)) s = ev /\
             read (memory :> bytes(pk,pksize)) s = num_of_bytelist ek /\ read events s = e)
        (\s. read PC s = ra /\
             (C_RETURN s = word 0xfffffffd \/
              C_RETURN s = (if mlkem_ek_check params ek then word 0 else word 0xfffffffc) /\
              (mlkem_ek_check params ek ==> ?m. LENGTH m = 32 /\
                 read (memory :> bytes(ss,32)) s = num_of_bytelist(FST(mlkem_encaps_internal params ek m)) /\
                 read (memory :> bytes(ct,ctsize)) s = num_of_bytelist(SND(mlkem_encaps_internal params ek m)))) /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = trace ct ss pk ek pc stackpointer ra (C_RETURN s = word 0xfffffffd) /\
                   memaccess_inbounds e2
                     [pk,pksize; ct,ctsize; ss,32; buf,32; word_sub stackpointer (word 20),20;
                      word_sub buf (word depth),depth; word(pc+got_randombytes),4;
                      word(pc+got_memset),4; word(pc+got_memcpy),4; ea,el;
                      word(pc+rodata_mlk_KeccakF_RoundConstants),192; word(pc+rodata_mlk_zetas),256]
                     [ct,ctsize; ss,32; buf,32; word_sub stackpointer (word 20),20;
                      word_sub buf (word depth),depth]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(ct,ctsize); memory :> bytes(ss,32);
                    memory :> bytes(buf,32); memory :> bytes(word_sub stackpointer (word 20),20);
                    memory :> bytes(word_sub buf (word depth),depth)])` in
  let stmt = if wipe then
    let vs,body = strip_forall stmt in
    let pre,post = dest_imp body in
    list_mk_forall(vs,mk_imp(mk_conj(`memset_full_contract mf ea el ev`,pre),post))
    else stmt in
  rhs(concl(REWRITE_CONV[](vsubst[mk_abs(`depth:num`,ok),`OK:num->int32->bool`] stmt)));;
