(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/lib/dec_select.ml";;
needs "mlkem/riscv/lib/check_pk.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

(* From the staged z bytes onward, both size and speed builds copy the
   ciphertext, compute J(z || c), select the shared secret and return to
   cleanup. Only the code before that copy differs. *)
let rv32_dec_fallback_stmt at image =
  at(vsubst[image,mk_var("MLKEM_IMAGE",type_of image)]
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   ?f. !e ss ct p c z key keep pc mr sp.
    let buf = word_add sp (word boff) and a = word_add sp (word keyoff)
    and d = word_add sp (word fallback) and src = word_add p (word zoff)
    and tmp = word_sub sp (word 592) in
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH c=ctlen /\ LENGTH z=32 /\
    ALLPAIRS nonoverlapping [tmp,592;buf,slen;d,32] [ss,32;ct,ctlen;src,32;word pc,libmlkem_size;ea,el] /\
    ALL (nonoverlapping (ss,32)) [a,32;word pc,libmlkem_size;ea,el]
    ==> ensures riscv
    (\s. ALL (\(v,b). bytes_loaded s v b) (MLKEM_IMAGE (pc:num) (val mc) (val mf) (mr:num)) /\
         read PC s = word(pc+entry) /\ read SP s=sp /\ read S1 s=ss /\ read ctreg s=ct /\ read zreg s=p /\
         read limitreg s=word_add sp (word limit) /\ word_xor (read A1 s) (read A0 s) =
                  (if keep then word 65535 else word 0) /\
         read(memory :> bytes(src,32)) s = num_of_bytelist z /\ read(memory :> bytes(ct,ctlen)) s=num_of_bytelist c /\
         read(memory :> bytes(a,32)) s=key /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s = word(pc+common) /\ read statusreg s=word 0 /\
         read(memory :> bytes(ss,32)) s = (if keep then num_of_bytelist(list_of_seq (shake256(APPEND z c)) 32) else key) /\
         (?e2. read events s=APPEND e2 e /\ e2=f ss ct p pc sp /\ memaccess_inbounds e2
          [ss,32;ct,ctlen;src,32;a,32;buf,slen;d,32;tmp,592;word(pc+got_memcpy),4;
           word(pc+got_memset),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el]
          [ss,32;tmp,592;buf,slen;d,32]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (CONS ctreg (CONS zreg (CONS statusreg savedregs))) ,,
     MAYCHANGE [memory :> bytes(ss,32);memory :> bytes(tmp,592);memory :> bytes(buf,slen);memory :> bytes(d,32)])`);;

let rv32_dec_fallback_trace at z_trace =
  at(vsubst[z_trace,`loadz:int32->int32->num->(32 address_uarch_event)list`]
  `\(ss:int32) (ct:int32) (p:int32) pc (sp:int32).
    let buf = word_add sp (word boff) and a = word_add sp (word keyoff)
    and d = word_add sp (word fallback) in
    ITLIST APPEND
     [[EventJump(word(pc+last),word(pc+common),T)];
      copy pc ss d (word 32:int32) (word(pc+after2):int32);
      [EventJump(word(pc+copy2),word(pc+plt_memcpy),T)];
      ENUMERATEL 32 (rv32_dec_select_events d a (pc+loop) (pc+br) (pc+exit));
      hash buf d (slen:num) pc (word_sub sp (word 592)) (word(pc+aftershake):int32);
      [EventJump(word(pc+shake),word(pc+mlkem_shake256),T)];
      copy pc (word_add sp (word ctoff)) ct (word ctlen) (word(pc+after1));
      [EventJump(word(pc+copy1),word(pc+plt_memcpy),T)];
      loadz p sp pc] []`);;

let RV32_DEC_SELECT_MASK = prove
 (`!keep. word_sub (word 0) (word_and (if keep then word 65535 else word 0) (word 255)):int32 =
      if keep then word 0xffffff01 else word 0`, GEN_TAC THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

let rv32_dec_fallback_rule mode at exec segment image loaded reads got_memcpy
      (hash_full,hash_correct,hash_safe) (copy_full,copy_correct,copy_safe)
      select prefix_trace prefix_steps stage_seed =
  let step i = prefix_steps+i in
  let functional = mode <> Dec_safety and trace = mode <> Dec_functional in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let key = at `word_add sp (word keyoff):int32` and dst = at `word_add sp (word fallback):int32` in
  let hash = `num_of_bytelist(list_of_seq (shake256(APPEND z c)) 32)` in
  let selected = vsubst[hash,`hash:num`] `if keep then hash else key:num` in
  let nums = [WORD_REDUCE_CONV `val(word 32:int32)`;WORD_REDUCE_CONV(at `val(word ctlen:int32)`);WORD_ADD_0;
              LENGTH_APPEND;ARITH_RULE(at `32+ctlen=slen`)] in
  let call label i target first data =
    RV32_IMAGE_STEPS_TAC exec (first--(i-1)) THEN RV32_JALR_STEP_TAC exec target i THEN
    RISCV_RESTORE_IMAGE_TAC reads (st i) THEN
    USE_THEN label (MP_TAC o SPECL (map (vsubst[st i,`s:riscvstate`]) (if trace then `read events s`::data else data))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC(nums @ [ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES]) THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC(nums @ [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  let copy i first n = call "copy" i `word(pc+plt_memcpy):int32` first
    ([`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`] @ (if functional then [n] else []) @ [`read RA s`]) in
  let put name full correct safe args lib = match mode with
    | Dec_joint -> CHECKPK_CHOOSE_TAC name (MATCH_MP(SPECL args full) lib)
    | Dec_safety -> CHECKPK_CHOOSE_TAC name (MATCH_MP(SPECL args safe) lib)
    | Dec_functional -> LABEL_TAC name (MATCH_MP(SPECL args correct) lib) in
  let joint = rv32_dec_fallback_stmt at image in
  prove((match mode with Dec_joint -> joint | Dec_safety -> dec_safe_stmt joint ["c";"z";"key"] (fun post -> [hd post;el 1 post;last post]) | Dec_functional -> dec_correct_stmt joint),
    MAP_EVERY X_GEN_TAC [`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
    DISCH_THEN(fun th -> let set,cp=CONJ_PAIR th in
      put "hash" hash_full
                 hash_correct hash_safe
                 [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
                 (if mode=Dec_safety then CONJUNCT2(MATCH_MP(SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] MEMSET_FULL_CONTRACT) set) else set) THEN
      put "copy" copy_full
                 copy_correct copy_safe [`mc:int32`;`ea:int32`;`el:num`;`ev:num`] cp) THEN
    (if trace then EXISTS_TAC(rv32_dec_fallback_trace at prefix_trace) else ALL_TAC) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_ADD_0] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP got_memcpy) THEN
    SUBGOAL_THEN (vsubst[segment,`segment:byte list`]
       `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                        loaded) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC reads THEN
    stage_seed functional copy THEN copy (step 5) (step 1) `num_of_bytelist c` THEN
    (if functional then SUBGOAL_THEN (vsubst[st(step 6),`s:riscvstate`](at `read(memory :> bytes(word_add sp (word boff),slen)) s = num_of_bytelist(APPEND z c)`)) ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE(at `slen=32+ctlen`);READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;FIPS203_NUM_OF_BYTELIST_APPEND] THEN
      CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0];ALL_TAC] else ALL_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
    CHECKPK_NORMALIZE_TAC THEN call "hash" (step 13) `word(pc+mlkem_shake256):int32` (step 7)
     [`read A0 s`;`read A2 s`;(if functional then `APPEND (z:byte list) c` else at `slen:num`);`pc:num`;`val(mc:int32)`;`mr:num`;`read SP s`;`read RA s`] THEN
    RV32_IMAGE_STEPS_TAC exec (step 15--step 17) THEN
    let current a = vsubst[a,`a:int32`;st(step 17),`s:riscvstate`] `read(memory :> bytes(a,32)) s` in
    MP_TAC(SPECL [mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,st(step 17));dst;key;(if functional then hash else current dst);(if functional then `key:num` else current key);`keep:bool`;`pc:num`]
      select) THEN
    ANTS_TAC THENL [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[RV32_DEC_SELECT_MASK] THEN RISCV_BIGSTEP_TAC exec (fst(dest_var(st(step 18)))) THEN
    TRY(CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[RV32_DEC_SELECT_MASK] THEN NO_TAC) THEN
    copy (step 23) (step 19) selected THEN RV32_IMAGE_STEPS_TAC exec (step 25--step 26) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    (if trace then W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
    MP_TAC(SPECL [dst;key;at `pc+loop:num`;at `pc+br:num`;at `pc+exit:num`] RV32_DEC_SELECT_INBOUNDS) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;WORD_ADD_0] THEN
    CHECKPK_NORMALIZE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC else ALL_TAC));;
