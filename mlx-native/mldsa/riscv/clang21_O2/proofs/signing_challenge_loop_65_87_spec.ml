(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_blocks_65_87.ml";;

let mldsa_rv32_challenge_state = new_definition
 `mldsa_rv32_challenge_state seedlen challenge block =
    keccak_squeeze (block+1) (mld_shake256_state seedlen challenge)`;;

let MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK_STMT =
 `!seedlen challenge block. keccak_f1600(mldsa_rv32_challenge_state seedlen challenge block) =
                        mldsa_rv32_challenge_state seedlen challenge (block+1)`;;

let MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK = assume_spec MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK_STMT;;

let MLDSA_SIGN_CHALLENGE_BLOCK_BYTE_STMT =
 `!seedlen challenge block cursor. cursor<136 ==>
    mld_shake256_byte seedlen challenge (136*block+cursor) =
    word(((val(mldsa_rv32_challenge_state seedlen challenge block) MOD 2 EXP 1088)
           DIV 2 EXP (8*cursor)) MOD 256)`;;

let MLDSA_SIGN_CHALLENGE_BLOCK_BYTE = assume_spec MLDSA_SIGN_CHALLENGE_BLOCK_BYTE_STMT;;

let mldsa_rv32_challenge_invariant = new_definition
 `mldsa_rv32_challenge_invariant tau seedlen sp poly challenge tested (s:riscvstate) <=>
    let block = (7+tested) DIV 136 in
    let cursor = (7+tested) MOD 136+1 in
    let data = mld_poly_challenge_step tau (mld_shake256_byte seedlen challenge) tested in
    let sponge = mldsa_rv32_challenge_state seedlen challenge block in
    read SP s = sp /\ read S1 s = poly /\ read S2 s = word_add sp (word 224) /\
    read S3 s = word 136 /\ read S7 s = word 1 /\ read S8 s = word 256 /\
    read A0 s = word cursor /\ read S6 s = word((256-tau)+FST data) /\
    (word_join (read S4 s) (read S5 s):int64) =
      word_ushr (mld_poly_challenge_signs(mld_shake256_byte seedlen challenge)) (FST data) /\
    read(memory :> wbytes(word_add sp (word 16))) s = sponge /\
    read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
    read(memory :> bytes(word_add sp (word 224),136)) s = val sponge MOD 2 EXP 1088 /\
    (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = SND data i)`;;

let mldsa_sign_challenge_iteration at exec refill available probe accept = prove
 ((at `!pc sp poly pos limit (candidate:byte).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    pos<=136 /\ limit<256 /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size]
    ==> ?delta. !e oldstate buffer lo hi coeffs mc mf rb.
    let refill = pos=136 in
    let cursor = if refill then 0 else pos in
    let newstate = if refill then keccak_f1600 oldstate else oldstate in
    let newbuffer = if refill then val newstate MOD 2 EXP 1088 else buffer in
    let index = val candidate in
    let keep = index<=limit in
    candidate = word((newbuffer DIV 2 EXP (8*cursor)) MOD 256)
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+loop_pc) /\ read SP s = sp /\ read S1 s = poly /\
          read A0 s = word pos /\ read S6 s = word limit /\ read S5 s = lo /\ read S4 s = hi /\
          read S2 s = word_add sp (word 224) /\ read S3 s = word 136 /\
          read S7 s = word 1 /\ read S8 s = word 256 /\
          read(memory :> wbytes(word_add sp (word 16))) s = oldstate /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = buffer /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = coeffs i) /\
          read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+(if keep /\ limit+1=256 then cleanup_pc else loop_pc)) /\
          read SP s = sp /\ read S1 s = poly /\ read S2 s = word_add sp (word 224) /\
          read S3 s = word 136 /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read A0 s = word(cursor+1) /\ read S6 s = word(if keep then limit+1 else limit) /\
          word_join (read S4 s) (read S5 s) =
            (if keep then word_ushr (word_join hi lo) 1 else word_join hi lo):int64 /\
          read(memory :> wbytes(word_add sp (word 16))) s = newstate /\
          read(memory :> bytes32(word_add sp (word 216))) s = word 136 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = newbuffer /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s =
             if keep /\ i=index then (if bit 0 lo then word_neg(word 1) else word 1)
             else if keep /\ i=limit then coeffs index else coeffs i) /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`),
  let buf = `word_add sp (word 224):int32` in
  let state n = mk_var("s"^string_of_int n,`:riscvstate`) in
  let events n = mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state n) in
  let snap n th =
    FIRST_ASSUM(fun ev ->
      if not(is_eq(concl ev) && lhs(concl ev)=events n) then failwith "events";
      MP_TAC(REWRITE_RULE[ev] th)) in
  let simp = [KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  let install name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let stored = prove
   (`!read_coeff output picked limit sign.
     (read_coeff:num->int32) picked = sign /\
     (~(picked=limit) ==> read_coeff limit = output picked) /\
     (!i. i<256 /\ ~(i=picked) /\ ~(i=limit) ==> read_coeff i = output i)
     ==> !i. i<256 ==> read_coeff i =
        if i=picked then sign else if i=limit then output picked else output i`,
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]) in
  let run =
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  TRY (MP_TAC (SPECL [`pc:num`;`sp:int32`] refill) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN DISCH_THEN(install "refill")) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun digit ->
  REWRITE_TAC(mldsa_rv32_challenge44_frame::simp) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  (FIRST_ASSUM(fun th -> if concl th=`pos=136` then ALL_TAC else failwith "full cursor") THEN
   REMOVE_THEN "refill" (MP_TAC o REWRITE_RULE simp o SPECL
     [`e:(32 address_uarch_event)list`;`oldstate:1600 word`;`mc:num`;`mf:num`;`rb:num`]) THEN
   ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s1"
   ORELSE
   (MP_TAC(SPECL [`pc:num`;`e:(32 address_uarch_event)list`;`pos:num`] available) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1")) THEN
  W(fun (asl,_) ->
    let full = exists (fun (_,th)->concl th=`pos=136`) asl in
    let cursor = if full then `0` else `pos:num` in
    let valbuf = if full then `val(keccak_f1600 oldstate) MOD 2 EXP 1088` else `buffer:num` in
    SUBGOAL_THEN (vsubst[cursor,`cursor:num`] `cursor<136`) ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (vsubst[buf,`buf:int32`;cursor,`cursor:num`]
      `read(memory :> bytes8(word_add buf (word cursor))) s1 = candidate`) ASSUME_TAC THENL
     [MP_TAC(SPECL [buf;`136`;valbuf;cursor;state 1] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[digit]; ALL_TAC] THEN
    snap 1 (SPECL [`pc:num`;events 1;buf;cursor;`limit:num`;`candidate:byte`] probe) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s2") THEN
  W(fun (asl,_) ->
   if not(exists (fun (_,th)->concl th=`val(candidate:byte)<=limit`) asl) then ALL_TAC else
    SUBGOAL_THEN `val(candidate:byte)<256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `candidate:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
    SUBGOAL_THEN `4*val(candidate:byte)+4<=1024 /\ 4*limit+4<=1024` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `read(memory :> bytes32(word_add poly (word(4*val(candidate:byte))))) s2 = coeffs(val candidate) /\
      (!i. i<256 /\ ~(i=val candidate) /\ ~(i=limit) ==>
           read(memory :> bytes32(word_add poly (word(4*i)))) s2 = coeffs i)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    snap 2 (SPECL [`pc:num`;events 2;`poly:int32`;`val(candidate:byte)`;`limit:num`;
      `lo:int32`;`hi:int32`;`(coeffs:num->int32)(val(candidate:byte))`;`coeffs:num->int32`]
      accept) THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_zx]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s3") THEN
  W(fun (_,w) -> RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (rand w)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[ADD_ASSOC;WORD_ADD_0;mldsa_rv32_challenge44_bounds] THEN
  REPEAT CONJ_TAC THEN
  TRY (MATCH_MP_TAC (BETA_RULE (SPECL
    [`\i. read(memory :> bytes32(word_add poly (word(4*i)))) (s3:riscvstate)`;
     `coeffs:num->int32`;`val(candidate:byte)`;`limit:num`;
     `if bit 0 (lo:int32) then word_neg(word 1) else word 1:int32`] stored)) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY (ABBREV_TAC `picked = val(candidate:byte)` THEN MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
  TRY (ABBREV_TAC `picked = val(candidate:byte)` THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (poly:int32,1024) (word(pc + load1),load1_size)` ASSUME_TAC THENL
   [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `pos=136` THEN ASM_CASES_TAC `val(candidate:byte)<=limit` THEN run);;

let mldsa_sign_challenge_stream_iteration at exec invariant iteration = prove
 ((at `!pc sp poly challenge tested.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size] /\
    mld_poly_challenge_terminates challenge_tau challenge_seedlen challenge /\
    tested < mld_poly_challenge_bytes challenge_tau (mld_shake256_byte challenge_seedlen challenge)
    ==> ?delta. !e mc mf rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+loop_pc) /\
          mldsa_rv32_challenge_invariant challenge_tau challenge_seedlen sp poly challenge tested s /\ read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(if tested+1 < mld_poly_challenge_bytes challenge_tau (mld_shake256_byte challenge_seedlen challenge)
                           then pc+loop_pc else pc+cleanup_pc) /\
          mldsa_rv32_challenge_invariant challenge_tau challenge_seedlen sp poly challenge (tested+1) s /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`),
  let stream = (at `mld_shake256_byte challenge_seedlen challenge`)
  and n = `tested:num` in
  let simp = [invariant;LET_DEF;LET_END_DEF;KECCAK_READ_STATE;
              ARITH_RULE (at `256-challenge_tau=challenge_start`);
              mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN
  let termination = REWRITE_RULE[mld_poly_challenge_terminates]
    (ASSUME (at `mld_poly_challenge_terminates challenge_tau challenge_seedlen challenge`)) in
  ABBREV_TAC (at `count = FST(mld_poly_challenge_step challenge_tau (mld_shake256_byte challenge_seedlen challenge) tested)`) THEN
  ABBREV_TAC (at `coeffs = SND(mld_poly_challenge_step challenge_tau (mld_shake256_byte challenge_seedlen challenge) tested)`) THEN
  ABBREV_TAC (at `byte = mld_shake256_byte challenge_seedlen challenge (8+tested)`) THEN
  ABBREV_TAC `pos = (7+tested) MOD 136+1` THEN
  ABBREV_TAC `block = (7+tested) DIV 136` THEN
  ABBREV_TAC (at `sponge = mldsa_rv32_challenge_state challenge_seedlen challenge block`) THEN
  ABBREV_TAC (at `signs = word_ushr (mld_poly_challenge_signs(mld_shake256_byte challenge_seedlen challenge)) count`) THEN
  MP_TAC(SPEC n (CONJUNCT2(MATCH_MP (SPECL [(at `challenge_tau:num`);stream] MLD_POLY_CHALLENGE_BYTES) termination))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN (at `count<challenge_tau`) ASSUME_TAC THENL [EXPAND_TAC "count" THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [(at `challenge_tau:num`);stream;n] MLD_POLY_CHALLENGE_BYTES_NEXT) THEN
  ASM_REWRITE_TAC[termination;mld_poly_challenge_accept;ARITH_RULE (at `256-challenge_tau=challenge_start`)] THEN
  DISCH_THEN(LABEL_TAC "end") THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPEC `7+tested` MLDSA44_CHALLENGE_CURSOR)) THEN
  REWRITE_TAC[ARITH_RULE `(7+n)+1=7+(n+1)`;ARITH_RULE `7+(n+1)=8+n`;
              ASSUME `(7+tested) MOD 136+1=pos`;ASSUME `(7+tested) DIV 136=block`] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`poly:int32`;`pos:num`;(at `challenge_start+count`);`byte:byte`]
    iteration) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `step_events:(32 address_uarch_event)list` (LABEL_TAC "iter")) THEN
  EXISTS_TAC `step_events:(32 address_uarch_event)list` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC(simp @ [mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI;
    ARITH_RULE `7+(n+1)=8+n`]) THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
      MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  ABBREV_TAC `lo = read S5 (s0:riscvstate)` THEN ABBREV_TAC `hi = read S4 (s0:riscvstate)` THEN
  SUBGOAL_THEN `bit 0 (lo:int32) <=> bit 0 (signs:int64)` ASSUME_TAC THENL
   [SUBGOAL_THEN `word_join (hi:int32) (lo:int32):int64 = signs` (SUBST1_TAC o SYM) THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[BIT_WORD_JOIN;DIMINDEX_32;DIMINDEX_64;ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN (at `bit 0 (lo:int32) <=>
                bit count (mld_poly_challenge_signs(mld_shake256_byte challenge_seedlen challenge))`) ASSUME_TAC THENL
   [UNDISCH_TAC `bit 0 (lo:int32) <=> bit 0 (signs:int64)` THEN
    ONCE_REWRITE_TAC[SYM(ASSUME
      (at `word_ushr (mld_poly_challenge_signs(mld_shake256_byte challenge_seedlen challenge)) count = signs`))] THEN
    REWRITE_TAC[BIT_WORD_USHR;DIMINDEX_64;ADD_CLAUSES;ARITH];ALL_TAC] THEN
  REMOVE_THEN "iter" (MP_TAC o REWRITE_RULE simp o SPECL
    [`e:(32 address_uarch_event)list`;`sponge:1600 word`;`val(sponge:1600 word) MOD 2 EXP 1088`;
     `lo:int32`;`hi:int32`;`coeffs:num->int32`;`mc:num`;`mf:num`;`rb:num`]) THEN
  ANTS_TAC THENL
   [ASM_CASES_TAC `pos=136` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN (at `keccak_f1600 sponge = mldsa_rv32_challenge_state challenge_seedlen challenge (block+1)`) SUBST1_TAC THENL
       [EXPAND_TAC "sponge" THEN REWRITE_TAC[MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK];ALL_TAC];
      EXPAND_TAC "sponge"] THEN
    EXPAND_TAC "byte" THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th)=`8+tested`
       then GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th] else NO_TAC) THEN
    ASM_SIMP_TAC[MLDSA_SIGN_CHALLENGE_BLOCK_BYTE];
    ALL_TAC] THEN
  RISCV_BIGSTEP_TAC exec "s1" THEN ENSURES_FINAL_STATE_TAC THEN
  MP_TAC(SPECL[(at `challenge_tau:num`);stream;n] MLD_POLY_CHALLENGE_STEP_ADD1) THEN
  ASM_REWRITE_TAC[mld_poly_challenge_accept;ARITH_RULE (at `256-challenge_tau=challenge_start`)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th;FST;SND]) THEN
  USE_THEN "end" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `pos=136` THEN ASM_CASES_TAC (at `val(byte:byte)<=challenge_start+count`) THEN
  (ASM_REWRITE_TAC[FST;SND;ADD_ASSOC;WORD_USHR_COMPOSE;BETA_THM;
     ARITH_RULE (at `(challenge_start+k)+1=256 <=> k+1=challenge_tau`)] THEN
   TRY (ASM_CASES_TAC (at `count+1=challenge_tau`) THEN ASM_REWRITE_TAC[ARITH_RULE (at `count+1=challenge_tau ==> challenge_start+count+1=256`)]) THEN
   ASM_REWRITE_TAC[MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK] THEN
   TRY (EXPAND_TAC "sponge" THEN ASM_REWRITE_TAC[MLDSA_SIGN_CHALLENGE_ADVANCE_BLOCK]) THEN
   ASM_SIMP_TAC[mld_poly_challenge_sign;GSYM ADD_ASSOC] THEN
   SUBST1_TAC (SYM(ASSUME
      (at `word_ushr (mld_poly_challenge_signs(mld_shake256_byte challenge_seedlen challenge)) count = signs`))) THEN
   REWRITE_TAC[BIT_WORD_USHR;DIMINDEX_64;ADD_CLAUSES;ARITH;WORD_USHR_COMPOSE] THEN
   ASM_REWRITE_TAC[]));;

let mldsa_sign_challenge_loop at exec invariant iteration = prove
 ((at `!pc sp poly challenge.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 poly /\
    nonoverlapping (word_sub sp (word 320),680) (poly,1024) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 320),680;poly,1024] [word pc,libmldsa_size] /\
    mld_poly_challenge_terminates challenge_tau challenge_seedlen challenge
    ==> ?delta. !e mc mf rb.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+loop_pc) /\
          mldsa_rv32_challenge_invariant challenge_tau challenge_seedlen sp poly challenge 0 s /\ read events s = e)
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s = word(pc+cleanup_pc) /\ read SP s = sp /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s =
                         mld_poly_challenge challenge_tau challenge_seedlen challenge i) /\
          read events s = APPEND delta e /\ mldsa_rv32_challenge44_bounds pc sp poly delta)
     (mldsa_rv32_challenge44_frame sp poly)`),
  let step = SPECL [`pc:num`;`sp:int32`;`poly:int32`;`challenge:num`;`i:num`]
    iteration in
  let count = (at `mld_poly_challenge_bytes challenge_tau (mld_shake256_byte challenge_seedlen challenge)`) in
  let ih = mk_forall(`i:num`,mk_imp(vsubst[count,`count:num`] `i<count`,snd(dest_imp(concl step)))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN ih (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM]) THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC step THEN
    ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `history:num->(32 address_uarch_event)list` (LABEL_TAC "steps")) THEN
  EXISTS_TAC (list_mk_icomb "ENUMERATEL" [count;`history:num->(32 address_uarch_event)list`]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_UP2_TAC count (at `pc+loop_pc`) (at `pc+cleanup_pc`)
   (at `\i s. mldsa_rv32_challenge_invariant challenge_tau challenge_seedlen sp poly challenge i s /\
          read events s = APPEND (ENUMERATEL i history) e /\
          mldsa_rv32_challenge44_bounds pc sp poly (ENUMERATEL i history)`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLD_POLY_CHALLENGE_BYTES_POS THEN
    ASM_REWRITE_TAC[GSYM mld_poly_challenge_terminates;ARITH_RULE (at `~(challenge_tau=0)`)];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ENUMERATEL;APPEND;mldsa_rv32_challenge44_bounds;memaccess_inbounds_def;ALL];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    USE_THEN "steps" (fun steps ->
      let run = SPEC `i:num` steps in
      let run = MP run (ASSUME (fst(dest_imp(concl run)))) in
      MP_TAC(REWRITE_RULE[mldsa_rv32_challenge44_frame;MAYCHANGE_REGS_PERMITTED_BY_ABI] (SPECL
        [`APPEND (ENUMERATEL i history) e:(32 address_uarch_event)list`;`mc:num`;`mf:num`;`rb:num`] run))) THEN
    RISCV_BIGSTEP_TAC exec "s1" THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mldsa_rv32_challenge44_bounds]) THEN
    ASM_REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;mldsa_rv32_challenge44_bounds;MEMACCESS_INBOUNDS_APPEND];
    REWRITE_TAC[invariant;LET_DEF;LET_END_DEF;mld_poly_challenge] THEN
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
