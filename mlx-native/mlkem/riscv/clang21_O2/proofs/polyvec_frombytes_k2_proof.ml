(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_frombytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_bytes_k2.ml";;
needs "lib/riscv/full.ml";;
needs "lib/mlkem_native_image.ml";;

let POLYVEC_FROMBYTES_SPLIT_STMT =
  `!a n s j.
        read (memory :> bytes(a,768)) s = n /\ j < 2
        ==> read (memory :> bytes(word_add a (word(384 * j)),384)) s =
            (n DIV 2 EXP (3072 * j)) MOD 2 EXP 3072`;;


let POLYVEC_FROMBYTES_FIELD_STMT =
  `!n k i.
        i < 256
        ==> ((n DIV 2 EXP k) MOD 2 EXP 3072 DIV 2 EXP (12 * i)) MOD 2 EXP 12 =
            (n DIV 2 EXP (k + 12 * i)) MOD 2 EXP 12`;;


let POLYVEC_FROMBYTES_SPLIT = prove
 (POLYVEC_FROMBYTES_SPLIT_STMT,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;
              ARITH_RULE `3072 * j = 8 * 384 * j`;
              ARITH_RULE `3072 = 8 * 384`;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let POLYVEC_FROMBYTES_FIELD = prove
 (POLYVEC_FROMBYTES_FIELD_STMT,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [DIV_MOD] THEN
  REWRITE_TAC[GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE
   `i < 256 ==> MIN 3072 (12 * i + 12) = 12 * i + 12`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; DIV_DIV]);;


let PVFB_CALLEE_CODE,_ = MLKEM_NATIVE_CLANG21_O2_IMAGE_CODE_RULES
  "mlkem_poly_frombytes" rv32im_mlkem_multilevel_O2_mlkem_poly_frombytes_mc;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLKEM_VEC2_BYTES_INIT_TAC MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL
    (MLKEM_VEC2_BYTES_TRACE "mlkem512_polyvec_frombytes" "mlkem_poly_frombytes" 384 512) `n:num` THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `read (memory :> bytes(a,768)) s = n`) (concl th)
    then MAP_EVERY (fun j ->
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV THENC
                           REWRITE_CONV[WORD_ADD_0])
        (MATCH_MP POLYVEC_FROMBYTES_SPLIT
           (CONJ th (ARITH_RULE(mk_binop `(<):num->num->bool`
                       (mk_small_numeral j) `2`)))))) [0;1]
    else failwith "") THEN
  MLKEM_VEC2_BYTES_STEPS_TAC MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_EXEC PVFB_CALLEE_CODE
    `pc + mlkem_poly_frombytes` `(n DIV 2 EXP 0) MOD 2 EXP 3072` `(n DIV 2 EXP 3072) MOD 2 EXP 3072` THEN
  CONJ_TAC THENL
   [POLYVEC_JOIN_TAC 2 THEN REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[WORD_RULE `word_add r (word (512 + 2 * i)):int32 =
                           word_add (word_add r (word 512)) (word (2 * i))`] THEN
    ASM_SIMP_TAC[POLYVEC_FROMBYTES_FIELD; ADD_CLAUSES];
    MLKEM_VEC2_BYTES_TRACE_TAC]);;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
