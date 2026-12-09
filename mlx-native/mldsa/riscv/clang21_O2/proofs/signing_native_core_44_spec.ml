(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_full_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_44_spec.ml";;

let MLDSA_SIGN44_NATIVE_LIST_RESULT_STMT =
 `!ext skl ml prel rndl.
   let key=(\j. EL j skl) in let mu=rv32_mldsa_mu ext skl ml prel in let m=num_of_bytelist mu in let r=num_of_bytelist rndl in
   mld_sign_status(rv32_mldsa44_native_mu skl mu rndl) =
     if mld_sign_ok_44 key m r then MLD_OK,num_of_bytelist(list_of_seq(mld_sign_sig_44 key m r) 2420)
     else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0`;;

let MLDSA_SIGN44_NATIVE_LIST_RESULT = assume_spec MLDSA_SIGN44_NATIVE_LIST_RESULT_STMT;;

let MLDSA_SIGN44_NATIVE_CORE_FROM_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign44_core_from_challenge rv32_mldsa44_native_core_full MLDSA_SIGN44_NATIVE_LIST_RESULT);;

let MLDSA_SIGN44_NATIVE_CORE =
  mldsa44_signing_discharge_challenge MLDSA_SIGN44_NATIVE_CORE_FROM_CHALLENGE;;
