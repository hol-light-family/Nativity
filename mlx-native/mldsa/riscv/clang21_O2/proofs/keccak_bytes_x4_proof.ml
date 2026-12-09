(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_x4_spec.ml";;

let MLDSA_NATIVE_KECCAKF1600X4_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_x4_bytes false;;

let MLDSA_NATIVE_KECCAKF1600X4_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_x4_bytes true;;
