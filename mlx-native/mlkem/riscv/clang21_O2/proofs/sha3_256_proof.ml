(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;
needs "mlkem/riscv/clang21_O2/sha3_256.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3.ml";;

let sha3_256_correct,sha3_256_safe,sha3_256_full =
  rv32_sha3_proof_tactics "mlkem_sha3_256" rv32im_mlkem_multilevel_O2_mlkem_sha3_256_mc 136 32 sha3_256;;

let MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,sha3_256_correct);;

let MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,sha3_256_safe);;

let MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,sha3_256_full);;
