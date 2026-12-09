(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_spec.ml";;

let MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f. !e st m n M pc addr_memcpy addr_randombytes sp ra.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 st /\ n < 2 EXP 32 /\
      PAIRWISE nonoverlapping [st,200;m,n;word_sub sp (word 320),320] /\
      ALLPAIRS nonoverlapping [st,200;word_sub sp (word 320),320]
                              [word pc,libmlkem_size;ea,el]
      ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs)
                (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
             read PC s = word(pc+mlkem_shake128_absorb_once) /\
             read SP s = sp /\ read RA s = ra /\ C_ARGUMENTS [st;m;word n] s /\
             read(memory :> bytes(ea,el)) s = ev /\
             read(memory :> bytes(m,n)) s = M /\ read events s = e)
        (\s. read PC s = ra /\
             read(memory :> wbytes st) s = keccak_absorb_once_state 168 31 n M /\
             (?es. read events s = APPEND es e /\ es = f st m n pc (word_sub sp (word 320)) ra /\
                   memaccess_inbounds es
                     [m,n;st,200;word_sub sp (word 320),320;
                      word(pc+rodata_mlk_KeccakF_RoundConstants),192;word(pc+got_memset),4;ea,el]
                     [st,200;word_sub sp (word 320),320]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(st,200);memory :> bytes(word_sub sp (word 320),320)])`;;

let MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_SHAKE128_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
