(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_iterations_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_choose_events.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_first_attempt_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_exit_44_spec.ml";;

(* The challenge-sampler adapter in signing_fips204_44_proof.ml discharges this contract.
   The only call in this image instance hashes a 32-byte challenge. *)
let rv32_mldsa44_sign_challenges = new_definition
 `rv32_mldsa44_sign_challenges mc mf rb ea el ev <=>
   !pc sp C. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
      nonoverlapping (word_add sp (word 0x7520),1024) (word_sub sp (word 752),752) /\
      ALLPAIRS nonoverlapping [word_add sp (word 0x7520),1024;word_sub sp (word 752),752]
              [word_add sp (word 0xac20),32;word pc,libmldsa_size;ea,el] /\
      mld_poly_challenge_terminates 39 32 C ==> rv32_mldsa44_sign_challenge pc sp mc mf rb ea el ev C`;;

let rv32_mldsa44_enter_events,MLDSA_SIGN44_ENTER_EVENTS =
  mldsa_signing_choose_events "rv32_mldsa44_enter_events" MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT;;

let rv32_mldsa44_exit_events,MLDSA_SIGN44_EXIT_EVENTS =
  mldsa_signing_choose_events "rv32_mldsa44_exit_events" MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXIT_AND_RETURN;;

let rv32_mldsa44_signature_trace = new_definition
 `rv32_mldsa44_signature_trace mc mf rb ea el ev sig m n pre k sk coins ext rho D pc sp ra =
    let restore=word_sub sp (word 2032) in
    let work=word_and (word_sub restore (word 0xa490)) (word 4294967264) in
    let last=rv32_mldsa44_last D in
    APPEND (rv32_mldsa44_exit_events mf ea el ev pc work restore ra sig (~(FST(SND(D last))=13)))
     (APPEND (rv32_mldsa44_loop_history pc (\i:num. rv32_mldsa44_iteration_trace mc mf ea el ev work sig pc rb)
                D [] (SUC last))
      (rv32_mldsa44_enter_events mc mf ea el ev pc restore work sig m n pre k coins sk ext rb rho))`;;

(* Relative to the bottom of the total 49248-byte scratch region, the
   local SP after the ABI prologue is at offset 5072 or 5088. *)
let MLDSA_SIGN44_STACK_CASES_STMT =
 `!base:int32. aligned 16 base ==>
    word_and (word_add base (word 5088)) (word 4294967264)=word_add base (word 5088) \/
    word_and (word_add base (word 5088)) (word 4294967264)=word_add base (word 5072)`;;

let MLDSA_SIGN44_STACK_CASES = assume_spec MLDSA_SIGN44_STACK_CASES_STMT;;

let MLDSA_SIGN44_REACHED_CHALLENGE_STMT =
 `!mc mf rb ea el ev pc sp sk mu rnd. rv32_mldsa44_sign_challenges mc mf rb ea el ev /\
   aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
   ALLPAIRS nonoverlapping [sp,0xac40;word_sub sp (word 4464),4464] [word pc,libmldsa_size;ea,el] ==>
   !i. i<=rv32_mldsa44_last(mld_sign_declass_44 sk mu rnd) ==>
    rv32_mldsa44_sign_challenge pc sp mc mf rb ea el ev (FST(mld_sign_declass_44 sk mu rnd i))`;;

let MLDSA_SIGN44_REACHED_CHALLENGE = assume_spec MLDSA_SIGN44_REACHED_CHALLENGE_STMT;;
