(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_return_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MATRIX_RETURN_TO_LOOP = prove
 (MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MATRIX_RETURN_TO_LOOP_STMT,
  let exec = MLDSA_SIGNING_EXEC "signature_matrix_return" (0xa1b8,0xa238) in
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MAP;APPEND]);;
