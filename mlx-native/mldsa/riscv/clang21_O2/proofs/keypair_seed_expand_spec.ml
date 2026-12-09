(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_seed_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake256_short_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_RV32_KEYPAIR_SEED_INPUT_STMT =
 `!s:riscvstate p. read(memory :> bytes(p,34)) s =
     val(read(memory :> bytes256 p) s) +
     2 EXP 256 * val(read(memory :> bytes16(word_add p (word 32))) s)`;;

let MLDSA_RV32_KEYPAIR_SEED_INPUT = assume_spec MLDSA_RV32_KEYPAIR_SEED_INPUT_STMT;;

(* From the first seed load to the instruction following the call, including
   the complete 128-byte SHAKE256 output. The code sets S9 and S10 to live
   stack addresses at level 44. Other preserved registers follow the frame
   of the seed-copy instructions and the callee's ABI. *)
let mldsa_rv32_keypair_seed_expand seed level k l first next off =
  let num = mk_small_numeral in
  let addr p i = vsubst [p,`p:int32`; num i,`i:num`] `word_add p (word i):int32` in
  let sp = `sp:int32` and coins = `coins:int32` and e = `e:(32 address_uarch_event)list` in
  let dst = addr sp off and out = addr sp (off+64) in
  let local = SPECL [e;sp;coins;`m:int256`;`pc:num`] seed in
  let _,run = dest_imp(concl local) in
  let _,args = strip_comb run in
  let s,post = dest_abs(el 2 args) in
  let rec leaves t = if is_conj t then leaves(lhand t) @ leaves(rand t) else [t] in
  let facts = leaves(rhs(concl(DEPTH_CONV BETA_CONV post))) in
  let reading reg = list_mk_icomb "read" [reg;s] in
  let trace_eq = find (fun t -> is_eq t && lhs t = reading `events`) facts in
  let delta = lhand(rhs trace_eq) in
  let live = filter (fun t -> is_eq t && exists (fun reg -> lhs t = reading reg) [`S9`;`S10`]) facts in
  let bind = vsubst [num k,`k:num`;num l,`l:num`;num first,`first:num`;num next,`next:num`;
    dst,`dst:int32`;out,`out:int32`;mk_abs(s,if live=[] then `T` else list_mk_conj live),`LIVE:riscvstate->bool`;
    el 3 args,`frame:riscvstate->riscvstate->bool`] in
  let body = bind `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 (mf:int32) /\
      ALLPAIRS nonoverlapping [dst,34;out,128;word_sub sp (word 528),528] [word pc,libmldsa_size;ea,el]
      ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
            read PC s = word(pc+first) /\ read SP s = sp /\ read A2 s = coins /\
            read(memory :> bytes256 coins) s = m /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+next) /\ LIVE s /\
            read(memory :> bytes(out,128)) s = num_of_bytelist(list_of_seq (mld_keypair_seedbuf k l (val m)) 128) /\
            (?e2. read events s = APPEND e2 e /\ e2 = trace sp coins pc /\
                  memaccess_inbounds e2 [coins,32;dst,34;out,128;word_sub sp (word 528),528;
                                         word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
                                        [dst,34;out,128;word_sub sp (word 528),528]))
       (frame ,, MAYCHANGE [memory :> bytes(out,128);memory :> bytes(word_sub sp (word 528),528)])` in
  let run = list_mk_forall([e;sp;coins;`m:int256`;`pc:num`;`cp:num`;`rb:num`],body) in
  let trace = find (fun v -> name_of v = "trace") (frees run) in
  let stmt = list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],
    mk_imp(`memset_full_contract mf ea el ev`,mk_exists(trace,run))) in
  let () = if frees stmt <> [] || type_vars_in_term stmt <> [] then failwith "open seed expansion statement" in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_seed_expansion") (first,next) in
  let imports = [`cp:num`;`val(mf:int32)`;`rb:num`] in
  let stack = addr `base:int32` 528 and tmp = addr `base:int32` (528+off)
  and result = addr `base:int32` (528+off+64) in
  let value = rhs(concl(NUM_REDUCE_CONV(bind `val(m:int256)+2 EXP 256*(k+256*l)`))) in
  let norm = REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `shake:int32->num->int32->num->num->int32->int32->(32 address_uarch_event)list`
       (LABEL_TAC "shake") o MATCH_MP (SPEC_ALL MLDSA_SHAKE256_SHORT_IMAGE_FULL)) THEN
    EXISTS_TAC(list_mk_abs([sp;coins;`pc:num`],bind(vsubst [delta,`delta:(32 address_uarch_event)list`]
      `APPEND ((shake:int32->num->int32->num->num->int32->int32->(32 address_uarch_event)list)
                out 128 dst 34 pc sp (word(pc+next))) delta`))) THEN
    X_GEN_TAC e THEN WORD_FORALL_OFFSET_TAC 528 THEN
    MAP_EVERY X_GEN_TAC [`base:int32`;coins;`m:int256`;`pc:num`;`cp:num`;`rb:num`] THEN
    REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
      WORD_RULE `word_sub (word_add p (word 528)) (word 528):int32 = p`] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL (`s0:riscvstate`::`pc:num`::imports) MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    LABEL_TAC "seed" seed THEN
    MLDSA_SIGNING_CALL_TAC exec "seed" [e;stack;coins;`m:int256`;`pc:num`] 1 THEN
    RULE_ASSUM_TAC (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o norm) THEN
    SUBGOAL_THEN (vsubst[tmp,`tmp:int32`;value,`v:num`] `read(memory :> bytes(tmp,34)) s1 = v`) ASSUME_TAC THENL
     [REWRITE_TAC[MLDSA_RV32_KEYPAIR_SEED_INPUT;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    MLDSA_SPONGE_CALL_TAC exec "shake"
      [`read events s`;result;`128`;tmp;`34`;value;`pc:num`;`cp:num`;`rb:num`;stack;`read RA s`] 2 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add p (word 528)) (word 528):int32 = p`]) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[mld_keypair_seedbuf; MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
                    GSYM APPEND_ASSOC;APPEND] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA44_KEYPAIR_INTERNAL_SEED_EXPANSION  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand
    MLDSA44_KEYPAIR_INTERNAL_SHAKE256_CALL 44 4 4 0x97c8 0x997c 0x1060);;

let MLDSA65_KEYPAIR_INTERNAL_SEED_EXPANSION  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand
    MLDSA65_KEYPAIR_INTERNAL_SHAKE256_CALL 65 6 5 0xe0fc 0xe298 0x1460);;

let MLDSA87_KEYPAIR_INTERNAL_SEED_EXPANSION  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand
    MLDSA87_KEYPAIR_INTERNAL_SHAKE256_CALL 87 8 7 0x129b8 0x12b54 0x1c60);;
