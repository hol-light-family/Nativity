(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_ntt_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_CHALLENGE_NTT  =
  mldsa_verify_internal_44_ntt 0xb30c 0x4820 4;;

let MLDSA_VERIFY_INTERNAL_44_T1_NTT  =
  mldsa_verify_internal_44_ntt 0xb378 0x20 2;;
