(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_ntt.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_RETURN_TO_Z  = assuming_proofs (fun () ->
  mldsa_signing_challenge_ntt "sign_challenge_ntt_65" 0xeb68 0xc120 49 48);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_RETURN_TO_Z  = assuming_proofs (fun () ->
  mldsa_signing_challenge_ntt "sign_challenge_ntt_87" 0x1348c 0x14120 60 64);;
