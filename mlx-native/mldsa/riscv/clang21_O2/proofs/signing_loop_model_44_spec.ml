(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The Arm and x86 signing interfaces expose the index of the first
   failed check as the second field of each attempt's declassification.
   For k=l=4, 13 means that all four z, eight row, and one hint check
   passed. The loop's last index and every decision are public given D. *)
let rv32_mldsa44_last = new_definition
 `rv32_mldsa44_last (D:num->num#num#(num->int32)#(num->byte)) =
     if ?i. i < 16382 /\ FST(SND(D i)) = 13
     then minimal i. i < 16382 /\ FST(SND(D i)) = 13
     else 16381`;;

let MLDSA_SIGN44_LAST_STMT =
 `!D. let last = rv32_mldsa44_last D in
        last < mld_max_signing_attempts 4 /\
        (!i. i < last ==> ~(FST(SND(D i)) = 13)) /\
        (~(FST(SND(D last)) = 13) ==> SUC last = mld_max_signing_attempts 4) /\
        (FST(SND(D last)) = 13 <=> ?i. i < 16382 /\ FST(SND(D i)) = 13)`;;

let MLDSA_SIGN44_LAST = assume_spec MLDSA_SIGN44_LAST_STMT;;

(* A declassification sequence contains an acceptance exactly when the
   native signing model accepts. Entries after the first acceptance are
   masked in the architecture-neutral definition. *)
let MLDSA_SIGN44_REACHED_STMT =
 `!N P. (?i. i < N /\ P i) <=>
          (?i. i < N /\ (if ?i. i < N /\ P i then
               i < (minimal j. j < N /\ P j) + 1 else i < N) /\ P i)`;;

let MLDSA_SIGN44_REACHED = assume_spec MLDSA_SIGN44_REACHED_STMT;;

let MLDSA_SIGN44_DECLASS_OK_STMT =
 `!sk mu rnd. FST(SND(mld_sign_declass_44 sk mu rnd
                      (rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd)))) = 13 <=>
              mld_sign_ok_44 sk mu rnd`;;

let MLDSA_SIGN44_DECLASS_OK = assume_spec MLDSA_SIGN44_DECLASS_OK_STMT;;

let rv32_mldsa44_loop_history = new_recursive_definition num_RECURSION
 `(rv32_mldsa44_loop_history pc delta D e 0 = e) /\
  (rv32_mldsa44_loop_history pc delta D e (SUC i) =
     APPEND (rv32_mldsa44_decision_events pc i (~(FST(SND(D i)) = 13)))
            (APPEND (delta i (D i)) (rv32_mldsa44_loop_history pc delta D e i)))`;;

(* The complete outer control trace is fixed by e, the caller's public
   delta function, and the same declassification D used on Arm and x86.
   Each reached attempt still owes the indicated machine-code triple. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP_STMT =
 `!pc sk mu rnd delta e J C.
    let D = mld_sign_declass_44 sk mu rnd in
    let last = rv32_mldsa44_last D in
    let h = rv32_mldsa44_loop_history pc delta D e in
    C ,, C = C /\ rv32_mldsa44_retry_frame subsumed C /\
    (!i s s'. J (SUC i) s /\ rv32_mldsa44_retry_frame s s' ==> J (SUC i) s') /\
    (!i. i <= last ==> ensures riscv
       (\s. rv32_mldsa44_loop_head pc i (h i) s /\ J i s)
       (\s. rv32_mldsa44_loop_test pc i (~(FST(SND(D i)) = 13)) (APPEND (delta i (D i)) (h i)) s /\
            J (SUC i) s) C)
    ==> ensures riscv
       (\s. rv32_mldsa44_loop_head pc 0 e s /\ J 0 s)
       (\s. rv32_mldsa44_loop_exit pc (~mld_sign_ok_44 sk mu rnd) (h(SUC last)) s /\
            J (SUC last) s) C`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_DECLASSIFIED_LOOP_STMT;;
