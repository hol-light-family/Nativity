(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_loop_spec.ml";;

let mldsa_rv32_absorb_trace = new_definition
 `mldsa_rv32_absorb_trace short first loop fx entry rate ctx (src:int32) pos len pc stackpointer ra
     :(32 address_uarch_event)list =
   if pos+len<rate then short ctx src pos len pc stackpointer ra else
   let ip = \n. word(pc+(entry+n)):int32 in
   let sp = word_sub stackpointer (word 32):int32 in
   let take = rate-pos in let left = len-take in let adv = word_add src (word take) in
   let start = CONS (EventJump(ip 56,ip 60,F)) (CONS (EventLoad(word_add ctx (word 200),4))
      (MAP (\n. EventStore(word_add sp (word n),4)) [4;8;12;16;20;24;28])) in
   let consumed = APPEND (first ctx src pos pc sp) start in
   let blocks = if left<rate then CONS (EventJump(ip 104,ip 160,T)) consumed else
      APPEND (loop ctx adv left pc sp) (CONS (EventJump(ip 104,ip 108,F)) consumed) in
   let count = rate*(left DIV rate) in let rest = left-count in
   let tail = APPEND (fx ctx (word_add adv (word count)) 0 rest pc (ip 188))
      (CONS (EventJump(ip 184,word(pc + mldsa_keccakf1600_xor_bytes),T)) blocks) in
   CONS (EventJump(ip 228,ra,T)) (APPEND
     (MAP (\n. EventLoad(word_add sp (word n),4)) [4;8;12;16;20;24;28])
     (CONS (EventStore(word_add ctx (word 200),4)) tail))`;;

let mldsa_rv32_shake_absorb name rate entry short first loop =
  let r = mk_small_numeral rate in
  let bind = vsubst [r,`r:num`;mk_small_numeral entry,`entry:num`] in
  let stmt = bind
   `?trace. !e ctx src (S:1600 word) pos len M pc cp ms rb stackpointer ra.
      aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\
      aligned 4 ctx /\ aligned 4 ra /\ pos<=r /\ len<2 EXP 32 /\
      nonoverlapping (ctx,204) (word_sub stackpointer (word 320),320) /\
      ALLPAIRS nonoverlapping [ctx,204;word_sub stackpointer (word 320),320] [src,len;word pc,libmldsa_size]
      ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
            C_ARGUMENTS [ctx;src;word len] s /\ read(memory :> wbytes ctx) s = S /\
            read(memory :> bytes32(word_add ctx (word 200))) s = word pos /\
            read(memory :> bytes(src,len)) s = M /\ read events s = e)
       (\s. read PC s = ra /\ read(memory :> wbytes ctx) s = FST(mld_keccak_absorb r S pos len M) /\
            read(memory :> bytes32(word_add ctx (word 200))) s = word(SND(mld_keccak_absorb r S pos len M)) /\
            (?e2. read events s = APPEND e2 e /\ e2 = trace ctx src pos len pc stackpointer ra /\
                  memaccess_inbounds e2 [ctx,204;src,len;word_sub stackpointer (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                        [ctx,204;word_sub stackpointer (word 320),320]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(ctx,204);memory :> bytes(word_sub stackpointer (word 320),320)])` in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+232) in
  let grab n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let regs = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] and imports = [`pc:num`;`cp:num`;`ms:num`;`rb:num`] in
  let sp = `word_add base (word 288):int32` and incoming = `word_add base (word 320):int32` in
  let take = bind `r-pos:num` in
  let adv = bind `word_add src (word(r-pos)):int32` in
  let left = bind `len-(r-pos):num` and bytes = bind `M DIV 2 EXP (8*(r-pos))` in
  let B = bind `keccak_f1600(word_xor (S:1600 word) (word(2 EXP (8*pos)*(M MOD 2 EXP (8*(r-pos))))))` in
  let count = vsubst[left,`left:num`] (bind `r*(left DIV r)`) in
  let rem = vsubst [left,`left:num`;count,`count:num`] `left-count:num` in
  let rwstack = [WORD_RULE `word_sub (word_add base (word 320)) (word 320):int32 = base`;
    WORD_RULE `word_sub (word_add base (word 320)) (word 32):int32 = word_add base (word 288)`;
    WORD_RULE `word_sub (word_add base (word 288)) (word 288):int32 = base`] in
  (* The side goals of the calls after the first block hold with the facts   *)
  (* without DIV or MOD and the bounds in keep. The arithmetic of            *)
  (* ASM_ARITH_TAC and NONOVERLAPPING_TAC does not finish on them when it is *)
  (* also given the other facts with DIV, such as the bytes                  *)
  (* M DIV 2 EXP (8*(r-pos)) after the first block.                          *)
  let div_free keep =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> not(mem (concl th) keep) &&
      can (find_term (fun t -> t = `(DIV)` || t = `(MOD)`)) (concl th)))) in
  let trace_tac = REWRITE_TAC[mldsa_rv32_absorb_trace;LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;MAP;APPEND;GSYM APPEND_ASSOC] THEN
    ASM_SIMP_TAC(rwstack @ [DIV_LT;MULT_CLAUSES;SUB_0;WORD_ADD_0;ADD_CLAUSES;
      WORD_RULE `word_add (word_add base (word 288)) (word k):int32 = word_add base (word(288+k))`]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC in
  let tail small n =
    let ptr = if small then adv else vsubst[adv,`adv:int32`;count,`count:num`] `word_add adv (word count):int32` in
    let len = if small then left else rem in
    let M = if small then bytes else vsubst [bytes,`W:num`;count,`count:num`] `W DIV 2 EXP (8*count)` in
    let state = if small then B else vsubst[B,`B:1600 word`;bytes,`W:num`;left,`left:num`] (bind `mld_keccak_absorb_blocks r B W (left DIV r)`) in
    let s = mk_var("s"^string_of_int n,`:riscvstate`) in
    (if small then ALL_TAC else
       MP_TAC(SPECL [s;adv;left;count;bytes] MLDSA_RV32_ABSORB_PREFIX_TAIL) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    let short_tail = vsubst[len,`l:num`;r,`r:num`] `l<r` in
    let fits = vsubst[len,`l:num`] `0+l<=200` in
    let keep = [vsubst[count,`count:num`;left,`left:num`] `count<=left`;short_tail;fits] in
    SUBGOAL_THEN fits ASSUME_TAC THENL [div_free [short_tail] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((n+1)--(n+6)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_xor_bytes):int32` (n+7) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;EXP;MULT_CLAUSES]
     ~side:(if small then ALL_TAC else div_free keep) exec "fx"
     ([`read events s`;`ctx:int32`;ptr;`0`;len;state;M;`pc:num`;`read RA s`] @ tl imports) (n+8) THEN
    RV32_IMAGE_STEPS_TAC exec ((n+9)--(n+19)) THEN RULE_ASSUM_TAC(REWRITE_RULE rwstack) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[FST;SND;DIV_LT;MULT_CLAUSES;SUB_0;mld_keccak_absorb_blocks;EXP;DIV_1;WORD_ADD_0] THEN trace_tac in
  prove(stmt,
    grab "short" short THEN grab "first" first THEN grab "loop" loop THEN
    grab "fx" MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let f n = find (fun v -> name_of v = n) (frees(concl(assoc n asl))) in
       EXISTS_TAC(list_mk_icomb "mldsa_rv32_absorb_trace" (map f ["short";"first";"loop";"fx"] @ [mk_small_numeral entry;r]))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ctx:int32`;`src:int32`;`S:1600 word`;`pos:num`;
      `len:num`;`M:num`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 320 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC(rwstack @ [KECCAK_READ_STATE;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC regs THEN ASM_CASES_TAC (bind `pos+len<r`) THENL
     [MLDSA_SIGNING_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "short"
       ([`e:(32 address_uarch_event)list`;`ctx:int32`;`src:int32`;`S:1600 word`;`pos:num`;`len:num`;`M:num`] @ imports @ [incoming;`ra:int32`]) 1 THEN
      RULE_ASSUM_TAC(REWRITE_RULE rwstack) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN trace_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN (bind `r-pos<=len /\ ~(len<r-pos) /\ r-pos<2 EXP 32 /\ len-(r-pos)<2 EXP 32`)
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (bind `word_sub (word r) (word pos):int32=word(r-pos)`) ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY (fun value -> SUBGOAL_THEN (vsubst[value,`v:num`] `val(word v:int32)=v`) ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_32];ALL_TAC]) [`len:num`;take;left] THEN
    RV32_IMAGE_STEPS_TAC exec (1--15) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "first"
       ([`read events s`;`ctx:int32`;`src:int32`;`S:1600 word`;`pos:num`;`len:num`;`M:num`] @ imports @ [sp]) 16 THEN
    SUBGOAL_THEN (vsubst[bytes,`W:num`;left,`left:num`] `W<2 EXP (8*left)`) ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check(fun th -> is_eq(concl th) && rhs(concl th)=bytes && can(find_term(fun t -> t=`s16:riscvstate`))(lhs(concl th)))) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BOUND];ALL_TAC] THEN
    MP_TAC(SPECL [r;`pos:num`;`len:num`;`M:num`;`S:1600 word`] MLDSA_RV32_ABSORB_AFTER_FIRST) THEN
    MP_TAC(SPECL [r;left;bytes;B] MLDSA_RV32_ABSORB_ZERO_TAIL) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    ASM_CASES_TAC (vsubst[left,`l:num`;r,`r:num`] `l<r`) THENL
     [RV32_IMAGE_STEPS_TAC exec [17] THEN tail true 17;
      SUBGOAL_THEN (vsubst[left,`l:num`;r,`r:num`] `r<=l`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec [17;18] THEN
      MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] ~side:(div_free []) exec "loop"
       ([`read events s`;`ctx:int32`;adv;B;left;bytes] @ imports @ [sp]) 19 THEN
      SUBGOAL_THEN (vsubst[count,`count:num`;rem,`remaining:num`;left,`left:num`;r,`r:num`]
        `count<=left /\ remaining<r`) STRIP_ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[MULT_SYM] THEN MP_TAC(SPECL [left;r] DIVISION) THEN
        CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;ALL_TAC] THEN tail false 19]);;

let MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb
  "mldsa_shake256_absorb" 136 (layout "mldsa_shake256_absorb")
    MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL
  MLDSA_SHAKE256_ABSORB_FIRST_BLOCK MLDSA_SHAKE256_ABSORB_REPEAT_LOOP);;

let MLDSA_NATIVE_SHAKE128_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake_absorb
  "mldsa_shake128_absorb" 168 (layout "mldsa_shake128_absorb")
    MLDSA_SHAKE128_ABSORB_SHORT_IMAGE_FULL
  MLDSA_SHAKE128_ABSORB_FIRST_BLOCK MLDSA_SHAKE128_ABSORB_REPEAT_LOOP);;
