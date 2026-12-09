(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_advance_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HINT_ROW_ADVANCE  =
  map mldsa_sign44_advance_hint_row (0--3);;
