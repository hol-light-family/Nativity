(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_pointwise_acc_montgomery_87_spec.ml";;

let MLDSA_RV32_DOT87_BOUNDS = prove
 (MLDSA_RV32_DOT87_BOUNDS_STMT,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_rv32_dot87_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_RV32_DOT87_INPUTS  =
  map (fun (a,x,j,c,disp) -> a,x,j,MLDSA_RV32_DOT_ADDRESS_RULE c disp j)
  [`a:int32`,`x :num->int32`,0,0,0;
   `b:int32`,`y :num->int32`,0,0,0;
   `a:int32`,`x :num->int32`,1,0,1024;
   `b:int32`,`y :num->int32`,1,0,1024;
   `a:int32`,`x :num->int32`,2,4096,4294965248;
   `a:int32`,`x :num->int32`,3,4096,4294966272;
   `b:int32`,`y :num->int32`,2,2047,1;
   `b:int32`,`y :num->int32`,3,3072,0;
   `a:int32`,`x :num->int32`,4,4096,0;
   `b:int32`,`y :num->int32`,4,3072,1024;
   `a:int32`,`x :num->int32`,5,6144,4294966272;
   `b:int32`,`y :num->int32`,5,6144,4294966272;
   `a:int32`,`x :num->int32`,6,6144,0;
   `b:int32`,`y :num->int32`,6,6144,0];;

let MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_RV32_DOT87_STMT,MLDSA_RV32_DOT87_INIT_TAC THEN
    MLDSA_RV32_DOT_ITER_TAC MLDSA_RV32_DOT87_EXEC 68 MLDSA_RV32_DOT87_INPUTS
      mldsa_rv32_dot87_events (MLDSA_RV32_DOT_EXPAND 7) MLDSA_RV32_DOT87_BRANCH);;
