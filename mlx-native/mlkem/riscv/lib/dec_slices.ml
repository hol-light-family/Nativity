(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "riscv/proofs/base.ml";;

let RV32_DEC_CT_SLICE = prove
 (`!a (l:byte list) k n s:riscvstate.
        read(memory :> bytes(a,LENGTH l)) s = num_of_bytelist l /\ k+n <= LENGTH l
        ==> read(memory :> bytes(word_add a (word k),n)) s = num_of_bytelist(mlkem_slice k n l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLKEM_SLICE_NUM] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;
