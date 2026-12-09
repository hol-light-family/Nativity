(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_fips204_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

let MLDSA_SIGN44_FIPS_LIST_RESULT_STMT =
 `!ext skl ml prel rndl. LENGTH skl=2560 /\ LENGTH rndl=32 /\
   (!i. i<1024 ==> mldsa_field 3 (mldsa_slice 512 384 skl) i <= &4) ==>
   let key=(\j. EL j skl) in let mu=rv32_mldsa_mu ext skl ml prel in let m=num_of_bytelist mu in let r=num_of_bytelist rndl in
   mld_sign_status(mldsa_sign_mu mldsa44 (SOME(mld_max_signing_attempts 4)) skl mu rndl) =
     if mld_sign_ok_44 key m r then MLD_OK,num_of_bytelist(list_of_seq(mld_sign_sig_44 key m r) 2420)
     else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0`;;

let MLDSA_SIGN44_FIPS_LIST_RESULT = assume_spec MLDSA_SIGN44_FIPS_LIST_RESULT_STMT;;
