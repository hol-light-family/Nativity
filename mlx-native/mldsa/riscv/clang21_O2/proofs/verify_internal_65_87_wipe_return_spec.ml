(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_wipe_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_return_spec.ml";;

(* The return contracts record the destination PC. Replay the shared
   epilogue with the restored value of RA in the postcondition as well. *)
let mldsa_verify_internal_wipe_return wipe return entry epilogue finish span =
  let exec = MLDSA_SIGNING_EXEC
    ("verify_internal_wipe_return_" ^ string_of_int entry) (entry,finish) in
  let return_exec = MLDSA_SIGNING_EXEC
    ("verify_internal_restore_ra_" ^ string_of_int entry) (epilogue,finish) in
  let rec record_ra tm =
    if tm = `read PC s = (ra:int32)` then
      `read PC s = (ra:int32) /\ read RA s = ra`
    else if is_abs tm then
      let v,b = dest_abs tm in mk_abs(v,record_ra b)
    else if is_comb tm then mk_comb(record_ra(rator tm),record_ra(rand tm))
    else tm in
  let return_with_ra =
    prove(record_ra(concl return),
      REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[C_RETURN] THEN ENSURES_INIT_TAC "s0" THEN
      RV32_IMAGE_STEPS_TAC return_exec (1--15) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
      CONJ_TAC THENL
       [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]) in
  let ranges = rand(find_term
    (fun t -> is_comb t && is_comb(rator t) &&
              is_const(rator(rator t)) &&
              fst(dest_const(rator(rator t))) = "ALL" &&
              type_of(rand t) = `: (num#num)list`)
    (concl wipe)) in
  let witness label th =
    X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC label) th in
  let apply_block label args state =
    USE_THEN label (fun th ->
      FIRST_ASSUM(fun initial ->
        if is_eq(concl initial) && lhs(concl initial) = hd args
        then MP_TAC(REWRITE_RULE[initial] (SPECL args th))
        else failwith "incoming events")) THEN
    REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL] THEN
    RISCV_BIGSTEP_TAC exec state in
  prove
   (vsubst [mk_small_numeral entry,`entry:num`;
            mk_small_numeral span,`span:num`;ranges,`ranges:(num#num)list`]
    `!mf ea el ev. memset_full_contract mf ea el ev ==>
      !pc sp base ra. aligned 4096 (word pc:int32) /\
      pc+libmldsa_size <= 2 EXP 32 /\ aligned 4 mf /\ aligned 16 sp /\
      aligned 16 base /\ aligned 4 ra /\
      ALL (nonoverlapping (word_add sp (word 32),span))
        [word pc,libmldsa_size;ea,el;word_add base (word 0x7c4),44]
      ==> ?delta. !e status r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 mc mr.
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs)
              (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\
            read S0 s = word_add base (word 0x7f0) /\ read S1 s = status /\
            read (memory :> bytes32(word_add base (word 0x7ec))) s = ra /\
            read (memory :> bytes32(word_add base (word 0x7e8))) s = r0 /\
            read (memory :> bytes32(word_add base (word 0x7e4))) s = r1 /\
            read (memory :> bytes32(word_add base (word 0x7e0))) s = r2 /\
            read (memory :> bytes32(word_add base (word 0x7dc))) s = r3 /\
            read (memory :> bytes32(word_add base (word 0x7d8))) s = r4 /\
            read (memory :> bytes32(word_add base (word 0x7d4))) s = r5 /\
            read (memory :> bytes32(word_add base (word 0x7d0))) s = r6 /\
            read (memory :> bytes32(word_add base (word 0x7cc))) s = r7 /\
            read (memory :> bytes32(word_add base (word 0x7c8))) s = r8 /\
            read (memory :> bytes32(word_add base (word 0x7c4))) s = r9 /\
            read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = ra /\ read RA s = ra /\ C_RETURN s = status /\
            read SP s = word_add base (word 0x7f0) /\
            read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
            read S3 s = r3 /\ read S4 s = r4 /\ read S5 s = r5 /\
            read S6 s = r6 /\ read S7 s = r7 /\ read S8 s = r8 /\ read S9 s = r9 /\
            ALL (\(off,n). read (memory :> bytes(word_add sp (word off),n)) s = 0) ranges /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta
              [word_add sp (word 32),span;word_add base (word 0x7c4),44;ea,el;word(pc + got_memset),4]
              [word_add sp (word 32),span])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),span)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      LABEL_TAC "wipe" (MATCH_MP (SPEC_ALL wipe) th)) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    REMOVE_THEN "wipe" (MP_TAC o SPECL [`pc:num`;`sp:int32`]) THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_THEN(witness "clear") THEN
    MP_TAC(SPECL [`pc:num`;`base:int32`;`ra:int32`] return_with_ra) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(witness "return") THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    apply_block "clear" [`read events s0`;`status:int32`;`mc:num`;`mr:num`] "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    apply_block "return" ([`read events s1`;`status:int32`] @
      map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--9)) "s2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_wipe_return
    MLDSA_VERIFY_INTERNAL_65_WIPE MLDSA_VERIFY_INTERNAL_65_RETURN
    0xf948 0xfa90 0xfacc 0x9bc0);;

let MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_wipe_return
    MLDSA_VERIFY_INTERNAL_87_WIPE MLDSA_VERIFY_INTERNAL_87_RETURN
    0x14254 0x14398 0x143d4 0x10cc0);;
