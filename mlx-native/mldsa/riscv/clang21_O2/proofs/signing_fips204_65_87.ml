(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_fips204_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_65_87_spec.ml";;

(* The last tested declassification entry selects the same result as
   bounded FIPS 204. Keep the shared theorem's packed s2 bounds and
   the original byte encodings of the key, message representative and
   randomness. *)
let mldsa_signing_last_result declass math =
  let args,_ = strip_forall(concl math) in
  let th = SPECL args math in
  let status = CONV_RULE (RAND_CONV (REWR_CONV COND_RAND))
                         (AP_TERM `mld_sign_status` (UNDISCH th)) in
  GENL args (DISCH (lhand(concl th))
    (REWRITE_RULE[mld_sign_status;GSYM declass] status));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_LOOP_FIPS204_RESULT =
  mldsa_signing_last_result MLDSA_SIGN65_DECLASS_OK MLD_FIPS204_SIGN_65;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_LOOP_FIPS204_RESULT =
  mldsa_signing_last_result MLDSA_SIGN87_DECLASS_OK MLD_FIPS204_SIGN_87;;
