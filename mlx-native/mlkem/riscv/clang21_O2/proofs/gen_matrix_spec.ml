(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_32_at_spec.ml";;

(* At K3 the ninth entry is a scalar SampleNTT. At K4 the four-way
   sampler handles all sixteen entries. Both functions reserve 320 bytes,
   then round SP down to 32 before calling the sampler. *)
let rv32_gen_matrix_full_stmt k symbol =
  vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(512*k*k),`size:num`;
         mk_small_numeral(layout symbol),`entry:num`]
  `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   ?f. !e a seed (rho:byte list) (transposed:int32) pc mr sp ra.
     let depth = if aligned 32 sp then 3648 else 3664 in
     let ws = [(a:int32),size;word_sub sp (word depth),depth] in
     let input = \i j. APPEND rho (if transposed=word 0 then [word j;word i] else [word i;word j]) in
     aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
     aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\ aligned 2 a /\ LENGTH rho=32 /\
     (!i j. i<k /\ j<k ==> mlkem_samplentt_terminates(input i j)) /\
     PAIRWISE nonoverlapping ws /\ ALLPAIRS nonoverlapping ws [seed,32;word pc,libmlkem_size;ea,el]
     ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
            read PC s=word(pc+entry) /\ read SP s=sp /\ read RA s=ra /\ C_ARGUMENTS [a;seed;transposed] s /\
            read(memory :> bytes(seed,32)) s=num_of_bytelist rho /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
       (\s. read PC s=ra /\ (!i j h. i<k /\ j<k /\ h<256 ==>
              ival(read(memory :> bytes16(word_add a (word(512*(k*i+j)+2*h)))) s)=mlkem_sample_ntt (input i j) h) /\
            (?es. read events s=APPEND es e /\ es=f a seed rho transposed pc sp ra /\
                  memaccess_inbounds es (APPEND ws [seed,32;ea,el;word(pc+got_memcpy),4;word(pc+got_memset),4;
                                                    word(pc+rodata_mlk_KeccakF_RoundConstants),192]) ws))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(a,size);memory :> bytes(word_sub sp (word depth),depth)])`;;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_gen_matrix_full_stmt 3 "mlkem768_gen_matrix";;
let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_gen_matrix_full_stmt 4 "mlkem1024_gen_matrix";;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_GEN_MATRIX_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let rv32_matrix_seed_copies =
  let ret r=vsubst[mk_small_numeral r,`ret:num`] `memcpy32_at_contract (word(pc+ret)) mc ea el ev` in
  mk_forall(`pc:num`,mk_imp(`aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32`,
       list_mk_conj(map ret [0xb9cc;0xb9e0;0xb9f4])));;

let rv32_gen_matrix_sites_stmt full =
  let outer,b=strip_forall full in
  list_mk_forall(outer,mk_imp(mk_conj(lhand(lhand b),rv32_matrix_seed_copies),rand b));;

let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES_STMT =
  rv32_gen_matrix_sites_stmt MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES =
  assume_spec MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES_STMT;;
