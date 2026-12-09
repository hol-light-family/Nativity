(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/dec_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_stmt.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_safe_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_callees.ml";;
needs "mlkem/riscv/lib/api_restate.ml";;

(* The theorems in the form of the proofs, with the contracts of the C
   library functions before the other variables (see
   mlkem/riscv/lib/api_restate.ml), and the theorems of the spec file
   from them. *)

let MLKEM1024_DEC_CORRECT_IMPORT = prove
 (dec_correct_stmt (dec_full_stmt 4),
  DEC_API_TAC Dec_functional 4);;

let MLKEM1024_DEC_SAFE_IMPORT = prove
 (dec_safe_stmt (dec_full_stmt 4) ["c"] (fun post -> [hd post;last post]),
  DEC_API_TAC Dec_safety 4);;

let MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RV32_API_CORRECT_TAC MLKEM1024_DEC_CORRECT_IMPORT);;

let MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_API_SAFE_TAC MLKEM1024_DEC_SAFE_IMPORT);;
