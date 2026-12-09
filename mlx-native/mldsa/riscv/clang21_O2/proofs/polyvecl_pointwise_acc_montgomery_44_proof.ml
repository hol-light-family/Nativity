(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_44_spec.ml";;

let MLDSA_RV32_DOT44_BOUNDS = prove
 (MLDSA_RV32_DOT44_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_rv32_dot44_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_RV32_DOT44_ADDRESSES  =
  map (fun (n,k) ->
  prove(vsubst [mk_small_numeral n,`disp:num`; mk_small_numeral k,`off:num`]
    `word_add (word_add a (word(2048 + 4*i))) (word disp):int32 =
     word_add a (word(4*(off+i)))`, REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD;
       WORD_RULE `word_add (word_add a (word_add x y)) z:int32 =
                  word_add a (word_add (word_add x z) y)`] THEN
     CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REFL_TAC)) [4294965248,0;4294966272,256;0,512;1024,768];;

let MLDSA_RV32_DOT44_VALUE_TAC  =
  MLDSA_RV32_DOT_VALUE_TAC (MLDSA_RV32_DOT_EXPAND 4);;

let MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_RV32_DOT44_STMT,MLDSA_RV32_DOT44_INIT_TAC THEN MLDSA_RV32_DOT44_ITER_TAC);;
