(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

(* The shared mathematical proof uses S1, S2 and T0 as variables.
   Restore all RV32 register names when its quotations have been read. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_sign.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

(* The actual outer loop reaches the successful cleanup block precisely
   when bounded FIPS 204 returns the encoded signature. The packed s2
   premise is the shared identity used by the native hint algorithm. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_LOOP_FIPS204_RESULT_STMT =
 `!sk mu rnd.
    mu < 2 EXP 512 /\ rnd < 2 EXP 256 /\
    (!i. i < 1024 ==> mldsa_field 3 (mldsa_slice 512 384 (list_of_seq sk 2560)) i <= &4)
    ==> let D = mld_sign_declass_44 sk mu rnd in
        mld_sign_status
          (mldsa_sign_mu mldsa44 (SOME (mld_max_signing_attempts 4))
             (list_of_seq sk 2560) (bytelist_of_num 64 mu) (bytelist_of_num 32 rnd)) =
        (if FST(SND(D(rv32_mldsa44_last D))) = 13
         then MLD_OK, num_of_bytelist(list_of_seq (mld_sign_sig_44 sk mu rnd) 2420)
         else MLD_ERR_SIGN_ATTEMPTS_EXHAUSTED,0)`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_LOOP_FIPS204_RESULT = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_LOOP_FIPS204_RESULT_STMT;;
