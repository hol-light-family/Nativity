(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_87_spec.ml";;

let MLDSA_SIGN87_NATIVE_LIST_RESULT_STMT =
 `!ext skl ml prel rndl.
   let key=(\j. EL j skl) in let mu=rv32_mldsa_mu ext skl ml prel in
   let m=num_of_bytelist mu in let r=num_of_bytelist rndl in
   mld_sign_status(rv32_mldsa_native_sign_mu mld_sign_ok_87 mld_sign_sig_87 4627 skl mu rndl) =
     if mld_sign_ok_87 key m r then MLD_OK,num_of_bytelist(list_of_seq(mld_sign_sig_87 key m r) 4627)
     else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0`;;

let MLDSA_SIGN87_NATIVE_LIST_RESULT = assume_spec MLDSA_SIGN87_NATIVE_LIST_RESULT_STMT;;

let MLDSA_SIGN87_NATIVE_CORE_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign_wide_core (layout "mldsa87_signature_internal") 0x199b0
    (layout "mldsa87_poly_challenge") 0x1348c 0x14120 0x1a120 60 64 4627
    rv32_mldsa87_native_core_full MLDSA_SIGN87_NATIVE_LIST_RESULT mld_sign_ok_87 mld_sign_sig_87 MLDSA_SIGN87_DECLASS_OK
    MLDSA_SIGN87_ENTER_EVENTS MLDSA_SIGN87_EXIT_EVENTS MLDSA_SIGN87_REACHED_CHALLENGE rv32_mldsa87_signature_trace
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ITERATIONS_FROM_RESPONSE);;
