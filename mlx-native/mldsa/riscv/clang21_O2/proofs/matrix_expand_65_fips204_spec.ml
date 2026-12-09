(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_fips204.ml";;

let MLDSA65_MATRIX_EXPAND_EAGER_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_matrix_expand_fips204 6 5
  MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
