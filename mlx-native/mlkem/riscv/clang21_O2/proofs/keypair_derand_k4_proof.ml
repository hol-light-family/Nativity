(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_functional_link.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_k4_safety_link.ml";;
needs "mlkem/riscv/lib/api_restate.ml";;

(* The theorems of the spec file from those of the proofs, which are
   stated in another form (see mlkem/riscv/lib/api_restate.ml). *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RV32_API_CORRECT_TAC
   MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_FUNCTIONAL_IMPORTS_LINKED);;

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_API_SAFE_TAC
   MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES);;
