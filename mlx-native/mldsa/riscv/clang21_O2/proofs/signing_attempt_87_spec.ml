(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_commitment_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_65_87.ml";;

(* The response theorem covers each ordered norm and hint-weight decision. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_FROM_RESPONSE  = assuming_proofs (fun () ->
  let at=mldsa_sign_wide_response_layout 8 7 64 75 524168 261768 0x134a0 0x13754 0x13d20 in
  let resp=mk_forall(`tag:num`,mk_imp(`tag<=24`,mldsa_sign_wide_response_stmt at)) in
  mldsa_sign_wide_attempt 8 7 64 60 75 524168 261768 0x13308
    (layout "mldsa87_poly_challenge") 0x1348c 0x13d20
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CHALLENGE_CALL_TO_Z
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CLEAR_WITH_MU resp MLDSA_SIGN87_RESPONSE_ENCODING);;
