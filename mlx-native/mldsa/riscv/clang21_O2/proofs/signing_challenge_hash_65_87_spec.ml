(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_hash_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HASH_CHALLENGE_CALL  = assuming_proofs (fun () ->
  mldsa_signing_challenge_hash 65 0xea8c (layout "mldsa65_poly_challenge") 6 128 48 0xc120
    0xdd20 0x10820 `S6`
    (mldsa_shake256_squeeze_partial 48));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HASH_CHALLENGE_CALL  = assuming_proofs (fun () ->
  mldsa_signing_challenge_hash 87 0x133b0 (layout "mldsa87_poly_challenge") 8 128 64 0x14120
    0x16520 0x1a120 `S10`
    MLDSA_SHAKE256_SQUEEZE64);;
