(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;
needs "lib/riscv/full.ml";;

let rv32_indcpa_keypair_image_definition name image =
  let equation =
 `rv32_indcpa_keypair_derand_full_contract params k entry pre pksize depth
      (mf:int32) (mc:int32) (mr:int32) ea el ev <=>
    ?de. !e pk sk coins d pc sp ra.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
      LENGTH d = 32 /\
      (!i j. i < k /\ j < k ==> mlkem_samplentt_terminates
        (APPEND (FST(mlkem_g(APPEND d [word k]))) [word j; word i])) /\
      ((k = 2 \/ k = 4) ==> nonoverlapping (word 0,1) (word_sub sp (word depth),depth)) /\
      PAIRWISE nonoverlapping [pk,pksize; sk,pre; coins,32; word_sub sp (word depth),depth] /\
      ALLPAIRS nonoverlapping [pk,pksize; sk,pre; word_sub sp (word depth),depth]
                              [word pc,libmlkem_size; ea,el]
      ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
               (MLKEM_IMAGE pc (val mc) (val mf) (val mr)) /\
             read PC s = word(pc + entry) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [pk; sk; coins] s /\
             read (memory :> bytes(coins,32)) s = num_of_bytelist d /\
             read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\ C_RETURN s = word 0 /\
             read (memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(kpke_keygen params d)) /\
             read (memory :> bytes(sk,pre)) s = num_of_bytelist(SND(kpke_keygen params d)) /\
             read (memory :> bytes(word_add pk (word pre),32)) s =
               num_of_bytelist(FST(mlkem_g(APPEND d [word k]))) /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = de pk sk coins pc sp ra (num_of_bytelist(FST(mlkem_g(APPEND d [word k])))) /\
                   memaccess_inbounds e2
                     [pk,pksize; sk,pre; coins,32; word_sub sp (word depth),depth;
                      word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el;
                      word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + rodata_mlk_zetas),256]
                     [pk,pksize; sk,pre; word_sub sp (word depth),depth]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(pk,pksize); memory :> bytes(sk,pre);
                    memory :> bytes(word_sub sp (word depth),depth)])` in
  let head,args = strip_comb(lhs equation) in
  let op = try mk_mconst(name,type_of head) with Failure _ -> mk_var(name,type_of head) in
  new_definition(mk_eq(list_mk_comb(op,args),
    vsubst[image,mk_var("MLKEM_IMAGE",type_of image)] (rhs equation)));;
