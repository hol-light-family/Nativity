(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_return_spec.ml";;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FILL_RANGES = prove
 (MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FILL_RANGES_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `i:num` THEN
    REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `64+i` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; (fun (asl,w) -> ACCEPT_TAC (WORD_RULE w) (asl,w))]]);;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_CONTAINED_REFL = prove
 (MLDSA_VERIFY_PRE_HASH_SHAKE256_44_CONTAINED_REFL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN MESON_TAC[]);;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_EVENTS_TAC  =
  let concrete = REWRITE_TAC[memaccess_inbounds_def; ALL; EX; FST; SND;
                   GSYM contained] THEN
    REWRITE_TAC (map (fun n -> SPEC `base:int32`
      (MLDSA_VERIFY_PRE_HASH_SHAKE256_44_SAVED_WORD_RANGE n))
      [4;8;12;16;20;24]) THEN NO_TAC in
  let widen = FIRST_ASSUM(fun th -> fun (asl,w) ->
    let f,args = strip_comb(concl th) in
    let g,bounds = strip_comb w in
    if f = g && length args = 3 && hd args = hd bounds
    then MP_TAC th (asl,w) else failwith "callee bounds") THEN
    MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
    REWRITE_TAC[ALL; EX; MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FILL_RANGES;
                MLDSA_VERIFY_PRE_HASH_SHAKE256_44_CONTAINED_REFL] THEN NO_TAC in
  let rec split (asl,w) =
    (FIRST [concrete; widen;
      CHANGED_TAC (REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND]) THEN
      CONJ_TAC THEN split;
      (fun gl ->
        let trace = hd(snd(strip_comb w)) in
        if is_list trace then failwith "concrete trace" else
        (ONCE_REWRITE_TAC[MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
          [concrete; split]) gl)] : tactic) (asl,w) in
  split;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_RETURN_RAW  =
  (* Match the RV32 effective addresses for the six ABI reloads. *)
  let reloads = map (fun i ->
    let slot = mk_small_numeral i in
    CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV)
      (WORD_RULE (vsubst [slot,`slot:num`]
        `word_sub base (word slot) =
          word_add base (word_neg (word slot)):int32`))) [4;8;12;16;20;24] in
  prove
 (`!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc base sp saved_ra (mc:int32) (mr:int32).
      aligned 4096 (word pc:int32) /\ pc + 94028 <= 2 EXP 32 /\
      aligned 16 base /\ aligned 32 sp /\
      aligned 4 saved_ra /\ aligned 4 mf /\
      nonoverlapping (sp,396) (word pc,libmldsa_size) /\
      nonoverlapping (sp,396) (word_sub base (word 24),24) /\
      nonoverlapping (word(pc + got_memset),4) (sp,396) /\
      nonoverlapping (sp,396) (ea,el)
      ==> ?delta. !e status r0 r1 r2 r3 r4.
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs)
              (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
            read PC s = word(pc+0xbbac) /\ read SP s = sp /\
            read S0 s = base /\ read S1 s = status /\
            read (memory :> bytes32(word_sub base (word 4))) s = saved_ra /\
            read (memory :> bytes32(word_sub base (word 8))) s = r0 /\
            read (memory :> bytes32(word_sub base (word 12))) s = r1 /\
            read (memory :> bytes32(word_sub base (word 16))) s = r2 /\
            read (memory :> bytes32(word_sub base (word 20))) s = r3 /\
            read (memory :> bytes32(word_sub base (word 24))) s = r4 /\
            read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = saved_ra /\ read RA s = saved_ra /\
            C_RETURN s = status /\ read SP s = base /\
            read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
            read S3 s = r3 /\ read S4 s = r4 /\
            (!i. i < 332 ==> read (memory :> bytes8(word_add sp (word(64+i)))) s = word 0) /\
            (!i. i < 64 ==> read (memory :> bytes8(word_add sp (word i))) s = word 0) /\
            read (memory :> bytes(ea,el)) s = ev /\ read events s = APPEND delta e /\
            memaccess_inbounds delta
              [sp,396;word_sub base (word 464),464;ea,el;word(pc + got_memset),4]
              [sp,396;word_sub base (word 24),24])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4] ,,
        MAYCHANGE [memory :> bytes(sp,396)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fill = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN `fill:num->int32->int32->int32->int32->(32 address_uarch_event)list`
      (LABEL_TAC "fill") fill) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  (* Events are prepended. The return and reloads precede the two PLT
     traces in the list, and each PLT trace precedes its caller's JALR. *)
  EXISTS_TAC
   `APPEND [EventJump(word(pc+0xbc00),saved_ra:int32,T);
            EventLoad(word_sub base (word 24),4); EventLoad(word_sub base (word 20),4);
            EventLoad(word_sub base (word 16),4); EventLoad(word_sub base (word 12),4);
            EventLoad(word_sub base (word 8),4); EventLoad(word_sub base (word 4),4)]
     (APPEND ((fill:num->int32->int32->int32->int32->(32 address_uarch_event)list)
                pc sp (word 0) (word 64) (word(pc+0xbbdc)))
       (CONS (EventJump(word(pc+0xbbd8),word(pc + plt_memset),T))
         (APPEND (fill pc (word_add sp (word 64)) (word 0) (word 332) (word(pc+0xbbc4)))
                 [EventJump(word(pc+0xbbc0),word(pc + plt_memset),T)])))` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 32 (sp:int32)` THEN REWRITE_TAC[aligned] THEN
    MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `16 divides 32`)];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o
    MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
   ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;
                         `val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC (1--5) THEN
  RV32_JALR_STEP_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC
    `word(pc + plt_memset):int32` 6 THEN
  MLDSA_SIGNING_CALL_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC "fill"
    [`read events s6`;`pc:num`;`read A0 s6`;`word 0:int32`;`word 332:int32`;
     `word(pc+0xbbc4):int32`] 7 THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC (8--12) THEN
  RV32_JALR_STEP_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC
    `word(pc + plt_memset):int32` 13 THEN
  MLDSA_SIGNING_CALL_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC "fill"
    [`read events s13`;`pc:num`;`read A0 s13`;`word 0:int32`;`word 64:int32`;
     `word(pc+0xbbdc):int32`] 14 THEN
  RULE_ASSUM_TAC (REWRITE_RULE reloads) THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC (15--23) THEN
  ASSUME_TAC (MATCH_MP RISCV_JALR_ALIGNED_MASK_WORD
    (ASSUME `aligned 4 (saved_ra:int32)`)) THEN
  RV32_IMAGE_STEPS_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_RETURN_EXEC [24] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;
    GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN FIRST
   [REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC reloads THEN REFL_TAC;
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `e2:(32 address_uarch_event)list`
      then SUBST1_TAC(SYM th) else failwith "first fill trace") THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `e2':(32 address_uarch_event)list`
      then SUBST1_TAC(SYM th) else failwith "second fill trace") THEN
    MLDSA_VERIFY_PRE_HASH_SHAKE256_44_EVENTS_TAC]);;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_ALIGNED_MASK = prove
 (MLDSA_VERIFY_PRE_HASH_SHAKE256_44_ALIGNED_MASK_STMT,
  GEN_TAC THEN REWRITE_TAC[aligned; DIVIDES_MOD] THEN
  MP_TAC(ISPECL [`x:int32`; `4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x MOD 16 < 16`;
           ARITH_RULE `x < 16 ==> x < 2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FRAME = prove
 (MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FRAME_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sp = word_sub base (word 448):int32 \/ sp = word_sub base (word 464)`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(BITBLAST_RULE
     `word_and base (word 15):int32 = word 0 ==>
      word_and (word_sub base (word 448)) (word 0xffffffe0) =
        word_sub base (word 448) \/
      word_and (word_sub base (word 448)) (word 0xffffffe0) =
        word_sub base (word 464)`) THEN
    UNDISCH_TAC `aligned 16 (base:int32)` THEN
    REWRITE_TAC[MLDSA_VERIFY_PRE_HASH_SHAKE256_44_ALIGNED_MASK];
    POP_ASSUM (DISJ_CASES_THEN SUBST1_TAC)] THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    EXISTS_TAC `word_sub base (word 464):int32` THEN EXISTS_TAC `464` THEN
    EXISTS_TAC `word pc:int32` THEN EXISTS_TAC `94028` THEN
    ASM_REWRITE_TAC[MLDSA_VERIFY_PRE_HASH_SHAKE256_44_CONTAINED_REFL] THEN
    REWRITE_TAC[CONTAINED] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST [EXISTS_TAC `16+i` THEN CONJ_TAC THENL
            [ASM_ARITH_TAC; (fun (asl,w) -> ACCEPT_TAC(WORD_RULE w) (asl,w))];
           EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC]));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_RETURN  =
  let raw = MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_RETURN_RAW in
  let imports, body = dest_imp (snd(strip_forall(concl raw))) in
  let args, implication = strip_forall body in
  let outer =
   `aligned 4096 (word pc:int32) /\ pc + 94028 <= 2 EXP 32 /\
    aligned 16 (base:int32) /\ aligned 32 (sp:int32) /\
    sp = word_and (word_sub base (word 448)) (word 0xffffffe0) /\
    aligned 4 (saved_ra:int32) /\ aligned 4 (mf:int32) /\
    nonoverlapping (word_sub base (word 464),464) (word pc:int32,94028) /\
    nonoverlapping (word_sub base (word 464),464) (ea:int32,el) /\
    nonoverlapping (word(pc + got_memset):int32,4) (sp,396) /\
    nonoverlapping (sp,396) (ea,el)` in
  prove(list_mk_forall(fst(strip_forall(concl raw)),
          mk_imp(imports,list_mk_forall(args,
            mk_imp(outer,snd(dest_imp implication))))),
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `nonoverlapping (sp:int32,396) (word pc:int32,94028) /\
      nonoverlapping (sp,396) (word_sub (base:int32) (word 24),24)`
     STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_VERIFY_PRE_HASH_SHAKE256_44_FRAME THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC (SPECL args (MATCH_MP (SPEC_ALL raw)
        (ASSUME imports))) THEN
      ASM_REWRITE_TAC[]]);;
