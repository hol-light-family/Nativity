(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_commitment_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_65_87.ml";;

(* The response theorem covers each ordered norm and hint-weight decision. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_FROM_RESPONSE  = assuming_proofs (fun () ->
  let at=mldsa_sign_wide_response_layout 6 5 48 55 524092 261692 0xeb7c 0xee30 0xbd20 in
  let resp=mk_forall(`tag:num`,mk_imp(`tag<=18`,mldsa_sign_wide_response_stmt at)) in
  mldsa_sign_wide_attempt 6 5 48 49 55 524092 261692 0xe9e4
    (layout "mldsa65_poly_challenge") 0xeb68 0xbd20
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CHALLENGE_CALL_TO_Z
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CLEAR_WITH_MU resp MLDSA_SIGN65_RESPONSE_ENCODING);;
