(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_fips204.ml";;

let MLDSA44_MATRIX_EXPAND_EAGER_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_matrix_expand_fips204 4 4
  MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
