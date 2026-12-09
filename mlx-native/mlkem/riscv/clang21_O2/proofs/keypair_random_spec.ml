(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_contract.ml";;

let MLKEM_RANDOM_KEYPAIR_STMT variant k =
  let pre = 384*k and symbol = "mlkem" ^ string_of_int variant in
  vsubst [parse_term symbol,`params:num#num#num#num#num`; mk_small_numeral k,`k:num`;
          mk_small_numeral pre,`pre:num`; mk_small_numeral(pre+32),`pksize:num`;
          mk_small_numeral(2*pre+96),`sksize:num`;
          mk_small_numeral(layout(symbol^"_indcpa_keypair_derand")),`callee:num`;
          mk_small_numeral(layout(symbol^"_keypair")),`entry:num`]
  `!depth mf mc (mr:int32) ea el ev.
      rv32_indcpa_keypair_derand_full_contract params k callee pre pksize depth mf mc mr ea el ev /\
      memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev /\
      randombytes_safety_contract mr ea el ev
      ==> ?trace. !e pk sk pc stackpointer ra buf.
       aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 4 mr /\
       word_and (word_sub stackpointer (word 96)) (word 4294967264) = buf /\
       (!d. LENGTH d = 32 ==> !i j. i < k /\ j < k ==> mlkem_samplentt_terminates
         (APPEND (FST(mlkem_g(APPEND d [word k]))) [word j; word i])) /\
       ((k = 2 \/ k = 4) ==> nonoverlapping (word 0,1)
          (word_sub stackpointer (word(MAX depth 544 + 112)),MAX depth 544 + 112)) /\
       PAIRWISE nonoverlapping [pk,pksize; sk,sksize; buf,64; word_sub stackpointer (word 20),20] /\
       ALLPAIRS nonoverlapping [pk,pksize; sk,sksize; buf,64; word_sub stackpointer (word 20),20]
         [word_sub buf (word depth),depth; word_sub buf (word 544),544] /\
       ALLPAIRS nonoverlapping [pk,pksize; sk,sksize; buf,64; word_sub stackpointer (word 20),20;
         word_sub buf (word depth),depth; word_sub buf (word 544),544] [word pc,libmlkem_size; ea,el]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
             read PC s = word(pc + entry) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [pk; sk] s /\ read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\
             (!i. i < 64 ==> read (memory :> bytes8(word_add buf (word i))) s = word 0) /\
             (C_RETURN s = word 0xfffffffd \/
              C_RETURN s = word 0 /\ ?d z. LENGTH d = 32 /\ LENGTH z = 32 /\
                 read (memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(mlkem_keygen_internal params d z)) /\
                 read (memory :> bytes(sk,sksize)) s = num_of_bytelist(SND(mlkem_keygen_internal params d z))) /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = trace pk sk pc stackpointer ra (C_RETURN s = word 0xfffffffd)
                           (read (memory :> bytes(word_add pk (word pre),32)) s) /\
                   memaccess_inbounds e2
                     [pk,pksize; sk,sksize; buf,64; word_sub stackpointer (word 20),20;
                      word_sub buf (word depth),depth; word_sub buf (word 544),544;
                      word(pc+got_randombytes),4; word(pc+got_memset),4; word(pc+got_memcpy),4; ea,el;
                      word(pc+rodata_mlk_KeccakF_RoundConstants),192; word(pc+rodata_mlk_zetas),256]
                     [pk,pksize; sk,sksize; buf,64; word_sub stackpointer (word 20),20;
                      word_sub buf (word depth),depth; word_sub buf (word 544),544]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(pk,pksize); memory :> bytes(sk,sksize);
                    memory :> bytes(buf,64); memory :> bytes(word_sub stackpointer (word 20),20);
                    memory :> bytes(word_sub buf (word depth),depth); memory :> bytes(word_sub buf (word 544),544)])`;;

let MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_KEYPAIR_STMT 512 2;;

let MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_KEYPAIR_STMT 768 3;;

let MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_KEYPAIR_STMT 1024 4;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
