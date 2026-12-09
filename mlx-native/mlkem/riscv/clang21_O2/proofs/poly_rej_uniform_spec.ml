(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==> ?f.
    !e r seed b pc mc mr sp ra.
      let depth=if aligned 32 sp then 1120 else 1136 in
      let ws=[r:int32,512;word_sub sp (word depth),depth] in
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
      aligned 2 r /\ aligned 4 ra /\ aligned 4 mf /\ LENGTH b=34 /\ mlkem_samplentt_terminates b /\
      PAIRWISE nonoverlapping ws /\ ALLPAIRS nonoverlapping ws [seed,34;word pc,libmlkem_size;ea,el]
      ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
            read PC s=word(pc+mlkem_poly_rej_uniform) /\ read SP s=sp /\ read RA s=ra /\
            C_ARGUMENTS [r;seed] s /\ read(memory :> bytes(seed,34)) s=num_of_bytelist b /\
            read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=ra /\ (!i. i<256 ==> ival(read(memory :> bytes16(word_add r (word(2*i)))) s)=mlkem_sample_ntt b i) /\
            (?es. read events s=APPEND es e /\ es=f r seed b pc sp ra /\
                  memaccess_inbounds es (APPEND ws [seed,34;ea,el;word(pc+got_memset),4;
                             word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512);memory :> bytes(word_sub sp (word depth),depth)])`;;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
