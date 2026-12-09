(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/calls.ml";;
needs "lib/riscv/full.ml";;

(* All three resolved thunks execute AUIPC t3, LW t3 and JALR t1.
   The slot equality identifies the LW address in the current image.
   JALR's zero displacement uses the caller's four-byte target alignment. *)

let RV32_LIBC_PLT_ENTER_TAC exec slot =
  let read_slot = vsubst [rhs(concl slot),`a:int32`]
                    `read (memory :> bytes32 a) s1 = (f:int32)` in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN
  UNDISCH_THEN read_slot (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM slot]) THEN
  RV32_IMAGE_STEPS_TAC exec [2] THEN
  SUBGOAL_THEN `word_add (read T3 s2) (word 0):int32 = f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ADD_0];
    RV32_JALR_STEP_TAC exec `f:int32` 3];;

(* Compose the three instruction steps with the libc call. The thunk has
   finished fetching instructions before libc writes the destination. *)

let RV32_LIBC_PLT_FRAME = prove
 (`!s0 s3 s4 dst n.
      (MAYCHANGE [PC] ,, MAYCHANGE [T3] ,, MAYCHANGE [events] ,,
       MAYCHANGE [T1]) s0 s3 /\
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(dst,n)]) s3 s4
      ==> (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(dst,n)]) s0 s4`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC
    (MESON[seq; subsumed]
       `(A ,, B) subsumed C ==> A x y /\ B y z ==> C x z`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI; ETA_AX] THEN
  SUBSUMED_MAYCHANGE_TAC);;

let RV32_LIBC_PLT_FINISH_TAC output args =
  REMOVE_THEN "libc" (MP_TAC o SPECL args) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s3:riscvstate`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RISCV_EVENTUALLY_MONO_AT THEN X_GEN_TAC `s4:riscvstate` THEN
  BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (vsubst [output,`out:int32`]
     `(MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(out,val(len:int32))]) s0 s4`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC RV32_LIBC_PLT_FRAME THEN EXISTS_TAC `s3:riscvstate` THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI];
    POP_ASSUM (fun th ->
      REWRITE_TAC[REWRITE_RULE[MAYCHANGE_REGS_PERMITTED_BY_ABI] th])];;

let RV32_LIBC_PLT_CORRECT_TAC exec slot contract output args =
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "libc" o REWRITE_RULE[contract]) THEN
  RV32_LIBC_PLT_ENTER_TAC exec slot THEN RV32_LIBC_PLT_FINISH_TAC output args;;

let RV32_LIBC_PLT_TRACE_TAC exec slot contract witness output args =
  REPEAT GEN_TAC THEN REWRITE_TAC[contract] THEN
  DISCH_THEN(fun th ->
    let ev = mk_var("external_events",type_of(fst(dest_exists(concl th)))) in
    X_CHOOSE_THEN ev (LABEL_TAC "libc") th) THEN
  EXISTS_TAC witness THEN BETA_TAC THEN CONV_TAC (DEPTH_CONV NUM_ADD_CONV) THEN
  RV32_LIBC_PLT_ENTER_TAC exec slot THEN
  RV32_LIBC_PLT_FINISH_TAC output (`read events s3`::args) THEN
  REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
              GSYM APPEND_ASSOC; APPEND; slot] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;
