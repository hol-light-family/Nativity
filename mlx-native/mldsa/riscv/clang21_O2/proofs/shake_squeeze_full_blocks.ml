(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_loop_spec.ml";;

let mldsa_rv32_shake_read_blocks rate =
  let n=mk_small_numeral in
  let at_rate = vsubst [n rate,`r:num`;n (8*rate),`bits:num`] in
  prove
 (at_rate `!n dst (S:1600 word) (s:riscvstate).
    (!i. i<n ==> read(memory :> bytes(word_add dst (word(r*i)),r)) s=
          val(keccak_f1600(keccak_squeeze i S)) MOD 2 EXP bits) ==>
    read(memory :> bytes(dst,r*n)) s=mldsa_rv32_squeeze_blocks r S n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;
       mldsa_rv32_squeeze_blocks;LT;EMPTY_GSPEC;NSUM_CLAUSES];
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "blocks") THEN
    REWRITE_TAC[ARITH_RULE(at_rate `r*SUC n=r*n+r`);ADD1;READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;MLDSA_X4_SQUEEZE_BLOCKS_STEP] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    SUBGOAL_THEN (at_rate `read(memory :> bytes(word_add dst (word(r*n)),r)) (s:riscvstate)=
       val(keccak_f1600(keccak_squeeze n S)) MOD 2 EXP bits`) SUBST1_TAC THENL
      [REMOVE_THEN "blocks" MATCH_MP_TAC THEN ARITH_TAC;ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REMOVE_THEN "blocks" MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* These scalar squeeze functions share the same loop and register allocation.
   Starting at the rate boundary calls the permutation once per block. *)
let mldsa_shake_squeeze_full_blocks rate entry blocks =
  let n=mk_small_numeral and len=rate*blocks in
  let exec=MLDSA_SIGNING_EXEC ("mldsa_shake_squeeze_"^string_of_int rate) (entry,entry+0xc0) in
  let stmt = vsubst [n rate,`rate:num`;n entry,`entry:num`;n len,`len:num`;n blocks,`blocks:num`]
   `!dst ctx pc sp ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ctx /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [(ctx,204);(dst,len);(word_sub sp (word 320),320);(word pc,libmldsa_size)]
    ==> ?delta. !e (S:1600 word) cp ms rb.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
          C_ARGUMENTS [dst;word len;ctx] s /\ read(memory :> wbytes ctx) s = S /\
          read(memory :> bytes32(word_add ctx (word 200))) s = word rate /\ read events s = e)
     (\s. read PC s = ra /\ read(memory :> wbytes ctx) s  = keccak_squeeze blocks S /\
          read(memory :> bytes32(word_add ctx (word 200))) s = word rate /\
          read(memory :> bytes(dst,len)) s = mldsa_rv32_squeeze_blocks rate S blocks /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [ctx,204;dst,len;word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                   [ctx,204;dst,len;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(ctx,204);memory :> bytes(dst,len);memory :> bytes(word_sub sp (word 320),320)])` in
  let read_blocks=mldsa_rv32_shake_read_blocks rate in
  prove (stmt,
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  witness "perm" MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "extract" MLDSA_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  MAP_EVERY X_GEN_TAC [`dst:int32`;`ctx:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 320 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  let stack = [WORD_RULE `word_sub (word_add base (word 320)) (word 320):int32 = base`;
               WORD_RULE `word_sub (word_add base (word 288)) (word 288):int32 = base`] in
  REWRITE_TAC(stack @ [PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] THEN
  RV32_IMAGE_STEPS_TAC exec (1--17) THEN
  let rec run i =
    let start=18+22*i in
    let state=funpow i (curry mk_comb `keccak_f1600`) `S:1600 word` in
    let next=mk_comb(`keccak_f1600`,state) and dst=if i=0 then `dst:int32` else
      vsubst[n(rate*i),`off:num`] `word_add dst (word off):int32` in
    RV32_IMAGE_STEPS_TAC exec (start--(start+2)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_permute):int32` (start+3) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(KECCAK_READ_STATE::stack) exec "perm"
      [`read events s`;`ctx:int32`;state;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`word_add base (word 288):int32`;`read RA s`] (start+4) THEN
    RV32_IMAGE_STEPS_TAC exec ((start+5)--(start+15)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_extract_bytes):int32` (start+16) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;EXP;DIV_1] exec "extract"
      [`read events s`;`ctx:int32`;dst;`0`;n rate;next;`pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] (start+17) THEN
    RV32_IMAGE_STEPS_TAC exec ((start+18)--(start+21)) THEN
    (if i+1<blocks then run(i+1) else RV32_IMAGE_STEPS_TAC exec ((start+22)--(start+32))) in
  run 0 THEN ENSURES_FINAL_STATE_TAC THEN
  let ks i=if i=0 then CONJUNCT1 keccak_squeeze else
    (LAND_CONV num_CONV THENC REWR_CONV(CONJUNCT2 keccak_squeeze))
      (list_mk_comb(`keccak_squeeze`,[n i;`S:1600 word`])) in
  let ks=map ks (0--blocks) in
  MP_TAC(SPECL[n blocks;`dst:int32`;`S:1600 word`;mk_var("s"^string_of_int(28+22*blocks),`:riscvstate`)]
     read_blocks) THEN
  ANTS_TAC THENL [CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC ks THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
                  ASM_REWRITE_TAC[WORD_ADD_0];ALL_TAC] THEN
  DISCH_THEN(fun th->REWRITE_TAC[SYM(CONV_RULE(DEPTH_CONV NUM_MULT_CONV) th)]) THEN
  ASM_SIMP_TAC(RISCV_JALR_ALIGNED_MASK_WORD::ks) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
