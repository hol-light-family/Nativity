(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CORE_FROM_CHALLENGE  =
  mldsa_sign44_core_from_challenge rv32_mldsa44_core_full MLDSA_SIGN44_FIPS_LIST_RESULT;;
