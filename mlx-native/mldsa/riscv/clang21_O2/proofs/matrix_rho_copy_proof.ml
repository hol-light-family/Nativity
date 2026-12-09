(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_rho_copy_spec.ml";;

let MLDSA44_MATRIX_RHO_COPY  =
  mldsa_matrix_rho_copy 44 0x9380;;

let MLDSA65_MATRIX_RHO_COPY  =
  mldsa_matrix_rho_copy 65 0xdc3c;;

let MLDSA87_MATRIX_RHO_COPY  =
  mldsa_matrix_rho_copy 87 0x1249c;;
