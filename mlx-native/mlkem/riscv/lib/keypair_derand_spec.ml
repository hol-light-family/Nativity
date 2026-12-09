(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/indcpa_keypair_contract.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

let rv32_keypair_derand_image_stmt image contract variant k =
  let pre = 384*k and symbol = "mlkem" ^ string_of_int variant in
  vsubst [image,mk_var("MLKEM_IMAGE",type_of image);
          contract,mk_var("CALLEE",type_of contract); parse_term symbol,`params:num#num#num#num#num`; mk_small_numeral k,`k:num`;
          mk_small_numeral pre,`pre:num`; mk_small_numeral(pre+32),`pksize:num`;
          mk_small_numeral(2*pre+96),`sksize:num`;
          mk_small_numeral(layout(symbol^"_indcpa_keypair_derand")),`callee:num`;
          mk_small_numeral(layout(symbol^"_keypair_derand")),`entry:num`]
  `!depth mf mc (mr:int32) ea el ev.
      CALLEE params k (callee:num) pre pksize depth mf mc mr ea el ev /\
      memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev
      ==> ?trace. !e pk sk coins (d:byte list) (z:byte list) pc stackpointer ra local.
       aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
       word_sub stackpointer (word 32) = local /\ LENGTH d = 32 /\ LENGTH z = 32 /\
       (!i j. i < k /\ j < k ==> mlkem_samplentt_terminates
         (APPEND (FST(mlkem_g(APPEND d [word k]))) [word j; word i])) /\
       ((k = 2 \/ k = 4) ==> nonoverlapping (word 0,1)
          (word_sub stackpointer (word(MAX depth 544 + 32)),MAX depth 544 + 32)) /\
       PAIRWISE nonoverlapping [pk,pksize; sk,sksize; local,32; coins,64] /\
       ALLPAIRS nonoverlapping [pk,pksize; sk,sksize; local,32; coins,64]
         [word_sub local (word depth),depth; word_sub local (word 544),544] /\
       ALLPAIRS nonoverlapping [pk,pksize; sk,sksize; local,32;
         word_sub local (word depth),depth; word_sub local (word 544),544] [word pc,libmlkem_size; ea,el]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (MLKEM_IMAGE pc (val mc) (val mf) (val mr)) /\
             read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [pk; sk; coins] s /\
             read (memory :> bytes(coins,32)) s = num_of_bytelist d /\
             read (memory :> bytes(word_add coins (word 32),32)) s = num_of_bytelist z /\ read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\
             C_RETURN s = word 0 /\
                 read (memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(mlkem_keygen_internal params d z)) /\
                 read (memory :> bytes(sk,sksize)) s = num_of_bytelist(SND(mlkem_keygen_internal params d z)) /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = trace pk sk coins pc stackpointer ra
                           (read (memory :> bytes(word_add pk (word pre),32)) s) /\
                   memaccess_inbounds e2
                     [pk,pksize; sk,sksize; coins,64; local,32;
                      word_sub local (word depth),depth; word_sub local (word 544),544;
                      word(pc+got_memset),4; word(pc+got_memcpy),4; ea,el;
                      word(pc+rodata_mlk_KeccakF_RoundConstants),192; word(pc+rodata_mlk_zetas),256]
                     [pk,pksize; sk,sksize; local,32;
                      word_sub local (word depth),depth; word_sub local (word 544),544]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(pk,pksize); memory :> bytes(sk,sksize);
                    memory :> bytes(local,32);
                    memory :> bytes(word_sub local (word depth),depth); memory :> bytes(word_sub local (word 544),544)])`;;
