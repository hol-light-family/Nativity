(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:4 ~scratch:64 (layout "mldsa44_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:4 ~scratch:64 (layout "mldsa44_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:4 ~scratch:64 (layout "mldsa44_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:4 ~scratch:64 (layout "mldsa44_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:4 ~scratch:64 (layout "mldsa44_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:4 ~scratch:64 (layout "mldsa44_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:4 ~scratch:64 (layout "mldsa44_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:4 ~scratch:64
    (layout "mldsa44_polyveck_invntt_tomont") `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:4 ~scratch:64 (layout "mldsa44_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:5 ~scratch:64 (layout "mldsa65_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:5 ~scratch:64 (layout "mldsa65_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:5 ~scratch:64 (layout "mldsa65_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:6 ~scratch:64 (layout "mldsa65_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:6 ~scratch:64 (layout "mldsa65_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:6 ~scratch:64 (layout "mldsa65_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:6 ~scratch:64 (layout "mldsa65_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:6 ~scratch:64
    (layout "mldsa65_polyveck_invntt_tomont") `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:6 ~scratch:64 (layout "mldsa65_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:7 ~scratch:64 (layout "mldsa87_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:7 ~scratch:64 (layout "mldsa87_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:7 ~scratch:64 (layout "mldsa87_polyvecl_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:8 ~scratch:64 (layout "mldsa87_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:8 ~scratch:64 (layout "mldsa87_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:8 ~scratch:64 (layout "mldsa87_polyveck_ntt")
    `mld_polyvec_map mld_poly_ntt`;;

let MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full ~lanes:8 ~scratch:64 (layout "mldsa87_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct ~lanes:8 ~scratch:64
    (layout "mldsa87_polyveck_invntt_tomont") `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe ~lanes:8 ~scratch:64 (layout "mldsa87_polyveck_invntt_tomont")
    `mld_polyvec_map mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECK_INVNTT_TOMONT_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

needs "lib/riscv/full.ml";;

needs "lib/riscv/polyvec_calls.ml";;

needs "lib/mlkem_native_image.ml";;

let mldsa_vec_word_offsets lanes = List.init (lanes-1) (fun i ->
  SPEC (mk_small_numeral(1024*(i+1)))
    (WORD_RULE `!n. word_add a (word(n+4*i)):int32 = word_add (word_add a (word n)) (word(4*i))`));;

let MLDSA_RV32_VEC_TRANSFORM_TAC full exec entry callee sites =
  let k = length sites and spills = if length sites=4 then [8;12] else [4;8;12] in
  let trace = rv32_polyvec_call_trace ~frame:48 full entry callee sites [`a:int32`,1024] spills in
  let maps = List.init k (fun j -> REWRITE_RULE[mld_poly_of;ADD_CLAUSES;MULT_CLAUSES;ETA_AX]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV)
      (SPECL [`f:(num->int32)->num->int32`;`x:num->int32`;mk_small_numeral j] MLD_POLYVEC_MAP_COEFF))) in
  X_CHOOSE_THEN `f:int32->num->int32->int32->(32 address_uarch_event)list`
    (LABEL_TAC "callee") full THEN EXISTS_TAC trace THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`; `a:int32`; `x:num->int32`;
    `pc:num`; `addr_memcpy:num`; `addr_memset:num`; `addr_randombytes:num`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; PAIRWISE; ALL;
              NONOVERLAPPING_CLAUSES] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_PRESERVED_TAC "initial_s0" `S0` THEN
  (if k > 4 then ENSURES_PRESERVED_TAC "initial_s1" `S1` else ALL_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `addr_memcpy:num`;
                         `addr_memset:num`; `addr_randombytes:num`]
                        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN
    REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(mldsa_vec_word_offsets k)) THEN
  RV32_POLYVEC_IMAGE_STEPS_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS exec callee sites (fun j ->
    let data = if j = 0 then `x:num->int32` else
      vsubst [mk_small_numeral(256*j),`n:num`] `\i. (x:num->int32)(n+i)` in
    [`read events s`; `read A0 s`; data; `pc:num`; `addr_memcpy:num`;
     `addr_memset:num`; `addr_randombytes:num`; `read SP s`; `read RA s`]) THEN

  let norm = WORD_RULE
    `(word_sub (word_add sp (word 64)) (word 48):int32 = word_add sp (word 16)) /\
     (word_sub (word_add sp (word 48)) (word 48):int32 = sp)` in
  RULE_ASSUM_TAC(REWRITE_RULE[norm]) THEN REWRITE_TAC[norm] THEN
  CONJ_TAC THENL [CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN ASM_SIMP_TAC(maps @ mldsa_vec_word_offsets k) THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[];
    W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];
    MONOTONE_MAYCHANGE_TAC];;
