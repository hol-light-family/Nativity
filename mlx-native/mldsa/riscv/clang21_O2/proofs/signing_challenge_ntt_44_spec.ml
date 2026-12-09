(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_ntt.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CHALLENGE_RETURN_TO_Z  = assuming_proofs (fun () ->
  mldsa_signing_challenge_ntt "sign_challenge_ntt_44" 0xa3ac 0x7520 39 32);;
