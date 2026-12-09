(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/consttime.ml";;

let RV32_ENUMERATEL_INBOUNDS = prove
 (`!n f rr wr. (!i. i<n ==> memaccess_inbounds (f i) rr wr)
             ==> memaccess_inbounds (ENUMERATEL n f) rr wr`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL];
    DISCH_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
                    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;
