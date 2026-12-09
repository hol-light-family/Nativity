(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_frame_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_choose_events.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reached_44_spec.ml";;

(* Name the public trace witness from the machine proof. Its defining
   predicate quantifies over all keys, masks, messages and indices. *)
let rv32_mldsa44_attempt_trace,MLDSA_SIGN44_ATTEMPT_EVENTS =
  mldsa_signing_choose_events "rv32_mldsa44_attempt_trace" MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ATTEMPT;;

let rv32_mldsa44_iteration_trace = new_definition
 `rv32_mldsa44_iteration_trace mc mf ea el ev sp sig pc rb (d:num#num#(num->int32)#(num->byte)) =
   rv32_mldsa44_attempt_trace mc mf ea el ev sp sig pc rb (FST d) (FST(SND d)) (FST(SND(SND d))) (SND(SND(SND d)))`;;

let MLDSA_SIGN44_REACHED_TAG_STMT =
 `!sk mu rnd i. i<=rv32_mldsa44_last(mld_sign_declass_44 sk mu rnd) ==>
     FST(SND(mld_sign_declass_44 sk mu rnd i))<=13 /\
     FST(mld_sign_declass_44 sk mu rnd i)<2 EXP 256`;;

let MLDSA_SIGN44_REACHED_TAG = assume_spec MLDSA_SIGN44_REACHED_TAG_STMT;;
