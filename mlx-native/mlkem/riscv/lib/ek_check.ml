(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

(* The vectors read exactly the first 384*k bytes; the remaining 32 bytes
   are rho. A 12-bit field used by the check lies wholly inside the prefix. *)

let ENC_DERAND_EK_CHECK_PREFIX = prove
 (`!k eta1 eta2 du dv ek. LENGTH ek = 384*k + 32 ==>
     (mlkem_ek_check (k,eta1,eta2,du,dv) ek <=>
      !i. i < 256*k ==>
        ((num_of_bytelist ek MOD 2 EXP (8*(384*k))) DIV 2 EXP (12*i)) MOD 2 EXP 12 < 3329)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MLKEM_EK_CHECK] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DIV_MOD_EXP_LOW; ARITH_RULE `i < 256*k ==> 12*i + 12 <= 8*(384*k)`]);;
