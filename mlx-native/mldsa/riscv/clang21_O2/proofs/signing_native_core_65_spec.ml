(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_65_spec.ml";;

let MLDSA_SIGN65_NATIVE_LIST_RESULT_STMT =
 `!ext skl ml prel rndl.
   let key=(\j. EL j skl) in let mu=rv32_mldsa_mu ext skl ml prel in
   let m=num_of_bytelist mu in let r=num_of_bytelist rndl in
   mld_sign_status(rv32_mldsa_native_sign_mu mld_sign_ok_65 mld_sign_sig_65 3309 skl mu rndl) =
     if mld_sign_ok_65 key m r then MLD_OK,num_of_bytelist(list_of_seq(mld_sign_sig_65 key m r) 3309)
     else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0`;;

let MLDSA_SIGN65_NATIVE_LIST_RESULT = assume_spec MLDSA_SIGN65_NATIVE_LIST_RESULT_STMT;;

let MLDSA_SIGN65_NATIVE_CORE_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign_wide_core (layout "mldsa65_signature_internal") 0x100b0
    (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820 49 48 3309
    rv32_mldsa65_native_core_full MLDSA_SIGN65_NATIVE_LIST_RESULT mld_sign_ok_65 mld_sign_sig_65 MLDSA_SIGN65_DECLASS_OK
    MLDSA_SIGN65_ENTER_EVENTS MLDSA_SIGN65_EXIT_EVENTS MLDSA_SIGN65_REACHED_CHALLENGE rv32_mldsa65_signature_trace
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ITERATIONS_FROM_RESPONSE);;
