(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_AND_NORM_GATE  =
  mldsa_sign44_hint_norm true mldsa_sign44_r0_statement MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_NORM_GATE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_AND_NORM_GATE  =
  mldsa_sign44_hint_norm false mldsa_sign44_ct0_statement MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_NORM_GATE;;
