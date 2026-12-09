(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROWS =
  map mldsa_sign87_z_rows (0--7);;
