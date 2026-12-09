(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/sha3_512_spec.ml";;
needs "mlkem/riscv/clang21_O2/sha3_512.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3.ml";;

let sha3_512_correct,sha3_512_safe,sha3_512_full =
  rv32_sha3_proof_tactics "mlkem_sha3_512" rv32im_mlkem_multilevel_O2_mlkem_sha3_512_mc 72 64 sha3_512;;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,sha3_512_correct);;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,sha3_512_safe);;

let MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,sha3_512_full);;
