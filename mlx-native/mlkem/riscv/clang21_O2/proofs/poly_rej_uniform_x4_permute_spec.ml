(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_transform.ml";;
needs "lib/riscv/keccak_xor.ml";;

needs "mlkem/riscv/lib/keccak_x4_permute.ml";;

let RV32_REJ_X4_PERMUTE_FULL_STMT =
  rv32_keccak_x4_permute_statement `rv32im_mlkem_multilevel_O2_image`;;

let RV32_REJ_X4_PERMUTE_FULL_PROOF () =
  rv32_keccak_x4_permute_rule `rv32im_mlkem_multilevel_O2_image`
    (MLKEM_RANDOM_WRAPPER_EXEC "mlkem_keccakf1600x4_permute")
    MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
    MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_REJ_X4_PERMUTE_FULL = assuming_proofs RV32_REJ_X4_PERMUTE_FULL_PROOF;;
