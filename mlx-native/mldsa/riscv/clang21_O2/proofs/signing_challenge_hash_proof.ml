(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_hash_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HASH_CHALLENGE_CALL  =
  mldsa_signing_challenge_hash 44 0xa2d0 (layout "mldsa44_poly_challenge") 4 192 32 0x7520
    0x8920 0xac20 `S3`
    MLDSA_VERIFY_SHAKE256_SQUEEZE32;;
