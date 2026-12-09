(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_stmt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_reject_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_reencrypt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_fallback_spec.ml";;

needs "mlkem/riscv/lib/dec_model.ml";;

let dec_model k = rv32_dec_model (dec_api_terms k) k;;

let dec_full_trace k =
  let api = dec_api_terms k and reject = dec_reject_terms k in
  let at t = reject(api t) in
  let frame = dest_small_numeral(api `frame:num`) in
  let spills op = mk_abs(`sp:int32`,mk_list(map(fun i ->
    vsubst[mk_small_numeral(frame-4*i),`off:num`] op) (rev(1--13)),`:32 address_uarch_event`)) in
  let add = vsubst [mk_small_numeral(dest_small_numeral(api `inner:num`)+16),`room:num`;
             mk_small_numeral(if k=2 then 0 else 2047),`zbase:num`;
             spills `EventLoad(word_add sp (word off):int32,4)`,`loads:int32->(32 address_uarch_event)list`;
             spills `EventStore(word_add sp (word off):int32,4)`,`stores:int32->(32 address_uarch_event)list`] in
  at(add `\(ss:int32) (ct:int32) (sk:int32) (ek:byte list) (h:byte list) pc (sp:int32) (ra:int32).
    let work = word_add sp (word(if aligned 32 sp then inner else room))
    and ok = num_of_bytelist h = num_of_bytelist(sha3_256 ek) in
    ITLIST APPEND
     [CONS (EventJump(word(pc+ret),ra,T)) (loads sp);
      wipe pc (word_add work (word msgoff)) (word 0:int32) (word 64:int32) (word(pc+ret3):int32);
      [EventJump(word(pc+wipe3),word(pc+plt_memset),T)];
      wipe pc (word_add work (word keyoff)) (word 0) (word 64) (word(pc+ret2));
      [EventJump(word(pc+wipe2),word(pc+plt_memset),T)];
      wipe pc (word_add work (word boff)) (word 0) (word wide) (word(pc+ret1));
      [EventJump(word(pc+wipe1),word(pc+plt_memset),T)];
      (if ok then APPEND (fallback ss ct (word_add sk (word zbase)) pc work)
                         (reencrypt ct sk (mlkem_slice pkelen 32 ek) pc work) else []);
      gate sk work pc ok;stores sp] []`);;

let DEC_API_TAC ?seed_copies mode k =
  let trace = mode <> Dec_functional and functional = mode <> Dec_safety in
  let api = dec_api_terms k and reject = dec_reject_terms k and exec = rv32_dec_exec k in
  let at t = reject(api t) and rank xs = el(k-2) xs in
  let frame = dest_small_numeral(api `frame:num`) and inner = dest_small_numeral(api `inner:num`) in
  let work t = vsubst [mk_small_numeral(inner+16),`room:num`] (api t) in
  let aligned t = prove(work t,REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN GEN_TAC THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN W(fun (_,w)-> ACCEPT_TAC(BITBLAST_RULE w))) in
  let realign = aligned `!sp:int32. aligned 16 sp ==> word_and (word_add sp (word room)) (word 4294967264) =
                            word_add sp (word(if aligned 32 sp then inner else room))`
  and work_aligned = aligned `!sp:int32. aligned 16 sp ==> aligned 32 (word_add sp (word(if aligned 32 sp then inner else room)):int32)` in
  let dk0 = api `mlkem_slice 0 pkelen dk` and ek = api `mlkem_slice pkelen eklen dk`
  and stored = api `mlkem_slice hoff 32 dk` and z = api `mlkem_slice zoff 32 dk` in
  let m = api(vsubst[dk0,`dk0:byte list`] `kpke_decrypt params dk0 c`) in
  let digest = vsubst[m,`m:byte list`;stored,`h:byte list`] `sha3_512(APPEND m h)` in
  let key = vsubst[digest,`g:byte list`] `num_of_bytelist(mlkem_slice 0 32 g)` in
  let candidate = api(vsubst[ek,`ek:byte list`;m,`m:byte list`;digest,`g:byte list`]
                         `kpke_encrypt params ek m (mlkem_slice 32 32 g)`) in
  let mismatch = mk_neg(mk_eq(candidate,`c:byte list`)) in
  let hval = mk_comb(`num_of_bytelist`,stored) and zreg = dec_gate_terms k `word_add sk (word zoff):int32` in
  let ok = vsubst[stored,`h:byte list`;ek,`ek:byte list`] `num_of_bytelist h = num_of_bytelist(sha3_256 ek)` in
  let valid,alg = dec_model k in
  let rho = prove(api `!dk:byte list. mlkem_slice pkelen 32 (mlkem_slice pkelen eklen dk) = mlkem_slice rhooff 32 dk`,
    GEN_TAC THEN MP_TAC(SPECL [api `pkelen:num`;`32`;api `pkelen:num`;api `eklen:num`;`dk:byte list`] MLKEM_SLICE_SLICE) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  let stack = flat(map(fun d -> map(fun n -> WORD_RULE(vsubst
    [mk_small_numeral d,`d:num`;mk_small_numeral n,`n:num`;mk_small_numeral(d-n),`delta:num`]
      `word_sub (word_add sp (word d)) (word n):int32 = word_add sp (word delta)`)) [544;592;inner]) [inner;inner+16]) in
  let norm = CHECKPK_NORMALIZE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE(WORD_ADD_0::stack)) THEN REWRITE_TAC(WORD_ADD_0::stack) in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let libs = [`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let choose name args full correct safe lib =
    if trace then CHECKPK_CHOOSE_TAC name (MATCH_MP(SPECL args (if functional then full else safe)) lib)
    else LABEL_TAC name (MATCH_MP(SPECL args correct) lib) in
  let slice offset n =
    MP_TAC(SPECL [`sk:int32`;`dk:byte list`;api offset;api n;`s0:riscvstate`] RV32_DEC_CT_SLICE) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN DISCH_TAC in
  let invoke label i data =
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state i) THEN
    USE_THEN label (MP_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPECL
      (map (vsubst[state i,`s:riscvstate`]) (if trace then `read events s`::data else data))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC(LENGTH_MLKEM_SLICE::rho::ALL::ALLPAIRS::NONOVERLAPPING_CLAUSES::WORD_ADD_0::stack) THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
    ASM_REWRITE_TAC(C_ARGUMENTS::COND_SWAP::LET_DEF::LET_END_DEF::MAYCHANGE_REGS_PERMITTED_BY_ABI::WORD_ADD_0::stack) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) THEN
    TRY(norm THEN ASM_REWRITE_TAC[COND_SWAP] THEN NO_TAC) in
  let wipe = CHECKPK_CALL_MEMSET_TAC exec (vsubst[at `wide:num`,`npacked:num`;`64`,`nvector:num`]) in
  let call i = RV32_IMAGE_STEPS_TAC exec ((i-5)--(i-1)) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` i THEN
               wipe i THEN TRY(ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) in
  let clear first =
    call first THEN call(first+7) THEN call(first+14) THEN RV32_IMAGE_STEPS_TAC exec ((first+16)--(first+32)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[valid;alg;LET_DEF;LET_END_DEF;COND_SWAP;COND_RAND] THEN
    norm THEN ASM_REWRITE_TAC[COND_ID] THEN REPEAT CONJ_TAC THEN (if trace then FIRST
     [W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;WORD_ADD_0;rho] THEN
      norm THEN RULE_ASSUM_TAC(REWRITE_RULE[rho]) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      MONOTONE_MAYCHANGE_TAC] else MONOTONE_MAYCHANGE_TAC) in
  let reencrypt_safe,base_imports = match seed_copies with
    | None ->
        if mode=Dec_safety && k=3 then
          failwith "K3 re-encryption safety requires seed-copy sites"
        (* The K3 safety argument is unused in joint and functional modes. *)
        else (rank [MLKEM512_DEC_REENCRYPT_SAFE;MLKEM768_DEC_REENCRYPT;
                    MLKEM1024_DEC_REENCRYPT_SAFE],I)
    | Some tagged -> tagged,CONJUNCT1 in
  MAP_EVERY X_GEN_TAC libs THEN DISCH_THEN(fun imports -> let both = base_imports imports in let set = CONJUNCT1 both in
    choose "gate" (hd libs::tl(tl libs)) (rank [MLKEM512_DEC_HASH_GATE;MLKEM768_DEC_HASH_GATE;MLKEM1024_DEC_HASH_GATE])
      (rank [MLKEM512_DEC_HASH_GATE_CORRECT;MLKEM768_DEC_HASH_GATE_CORRECT;MLKEM1024_DEC_HASH_GATE_CORRECT])
      (rank [MLKEM512_DEC_HASH_GATE;MLKEM768_DEC_HASH_GATE;MLKEM1024_DEC_HASH_GATE]) set THEN
    choose "reencrypt" libs (rank [MLKEM512_DEC_REENCRYPT;MLKEM768_DEC_REENCRYPT;MLKEM1024_DEC_REENCRYPT])
      (rank [MLKEM512_DEC_REENCRYPT_CORRECT;MLKEM768_DEC_REENCRYPT_CORRECT;MLKEM1024_DEC_REENCRYPT_CORRECT])
      reencrypt_safe imports THEN
    choose "fallback" libs (rank [MLKEM512_DEC_FALLBACK;MLKEM768_DEC_FALLBACK;MLKEM1024_DEC_FALLBACK])
      (rank [MLKEM512_DEC_FALLBACK_CORRECT;MLKEM768_DEC_FALLBACK_CORRECT;MLKEM1024_DEC_FALLBACK_CORRECT])
      (rank [MLKEM512_DEC_FALLBACK_SAFE;MLKEM768_DEC_FALLBACK_SAFE;MLKEM1024_DEC_FALLBACK_SAFE]) both THEN
    choose "wipe" (hd libs::tl(tl libs)) MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL
                                         MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
                                         MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL set) THEN
  (if trace then EXISTS_TAC(dec_full_trace k) THEN X_GEN_TAC `e:(32 address_uarch_event)list` else ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC ([`ss:int32`;`ct:int32`;`sk:int32`;`dk:byte list`] @
    (if functional then [`c:byte list`] else []) @ [`pc:num`;`mr:num`]) THEN
  WORD_FORALL_OFFSET_TAC frame THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_RETURN;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC ("initial_" ^ name_of reg) reg)
    [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] THEN ENSURES_INIT_TAC "s0" THEN
  (if functional then ALL_TAC else
    ABBREV_TAC (api `c = bytelist_of_num ctlen (read(memory :> bytes(ct,ctlen)) s0)`) THEN
    SUBGOAL_THEN (api `LENGTH c = ctlen /\ read(memory :> bytes(ct,ctlen)) s0 = num_of_bytelist c`)
      (CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "c" THEN SIMP_TAC[LENGTH_BYTELIST_OF_NUM;READ_COMPONENT_COMPOSE;
                                   NUM_OF_BYTELIST_OF_NUM_EQ;READ_BYTES_BOUND_ALT];ALL_TAC]) THEN
  slice `0` `pkelen:num` THEN slice `pkelen:num` `eklen:num` THEN slice `hoff:num` `32` THEN slice `zoff:num` `32` THEN
  SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                     MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--16) THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP realign th]) THEN ASSUME_TAC(MATCH_MP work_aligned th)) THEN
  ASM_CASES_TAC `aligned 32 (sp:int32)` THEN (POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  invoke "gate" 16 [`ss:int32`;`ct:int32`;`sk:int32`;`read SP s`;ek;hval;`pc:num`;`val(mc:int32)`;`mr:num`] THEN
  ASM_CASES_TAC ok THEN POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [invoke "reencrypt" 17 [`ct:int32`;`sk:int32`;dk0;ek;stored;`c:byte list`;`pc:num`;`mr:num`;`read SP s`] THEN
    W(fun (asl,_) ->
      let data = if functional then [`c:byte list`;z;key;mismatch] else
        let mask = `word_xor (read A1 s18) (read A0 s18)` in
        let eq = find (fun t -> is_eq t && lhs t = mask) (map (concl o snd) asl) in
        [fst(dest_cond(rhs eq))] in
      invoke "fallback" 18 ([`ss:int32`;`ct:int32`;zreg] @ data @
        [`pc:num`;`mr:num`;`read SP s`])) THEN
    clear 25;
    RV32_IMAGE_STEPS_TAC exec [18] THEN clear 24]);;
