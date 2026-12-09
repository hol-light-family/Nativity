(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_weak_spec.ml";;
needs "mlkem/riscv/lib/api_restate.ml";;

(* The theorems of the spec file from those of the proofs, which are
   stated in another form (see mlkem/riscv/lib/api_restate.ml). *)

let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RV32_API_CORRECT_TAC
   (PURE_REWRITE_RULE[rv32_enc_derand_correct_contract]
     MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_WEAK));;

let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_API_SAFE_TAC
   (PURE_REWRITE_RULE[rv32_enc_derand_safe_contract]
     MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_WEAK_AT_SEED_COPIES));;
