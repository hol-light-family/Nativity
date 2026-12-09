(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_spec.ml";;

let MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK = prove
 (MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK_STMT,
  let sample len =
    REWRITE_RULE[ARITH_RULE `8*8=64`;ARITH_RULE `8*136=1088`]
      (MP (SPECL [`32`;`challenge:num`;mk_small_numeral len] MLDSA_SHAKE256_FIRST_OUTPUT)
          (ARITH_RULE (vsubst [mk_small_numeral len,`len:num`] `len<=136`))) in
  let clip = REWRITE_RULE[ARITH_RULE `8*8=64 /\ MIN 136 8=8`]
    (SPECL [`a:int32`;`136`;`8`;`read memory (s:riscvstate)`]
      (INST_TYPE [`:32`,`:N`] READ_BYTES_MOD)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[sample 136;
    GSYM (READ_MEMORY_MERGE_CONV 1 `read(memory :> bytes64(a:int32)) (s:riscvstate)`)] THEN DISCH_THEN
   (MP_TAC o AP_TERM `\n:num. n MOD 2 EXP 64`) THEN BETA_TAC THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN;ARITH_RULE `MIN 1088 64=64`;mld_poly_challenge_signs;sample 8] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [GSYM VAL_EQ] THEN
  REWRITE_TAC[BYTES64_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_64;
              ARITH_RULE `64 DIV 8=8`;VAL_WORD;MOD_MOD_REFL;clip]);;

let MLDSA44_CHALLENGE_ZERO_COEFFS = prove
 (MLDSA44_CHALLENGE_ZERO_COEFFS_STMT,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_0;BYTES32_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;
    DIMINDEX_32;ARITH_RULE `32 DIV 8=4`] THEN
  MP_TAC(AP_TERM `\n:num. (n DIV 2 EXP (8*(4*i))) MOD 2 EXP (8*4)`
    (ASSUME `read(memory :> bytes(poly,1024)) (s:riscvstate)=0`)) THEN BETA_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD;DIV_0;MOD_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `i<256 ==> MIN (1024-4*i) 4=4`]);;

let MLDSA44_CHALLENGE_LOCAL_SP = prove
 (MLDSA44_CHALLENGE_LOCAL_SP_STMT,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `word_sub base (word 16):int32` MLDSA_UNIFORM_LOCAL_SP) THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub base (word 16)) (word 352):int32=word_add base (word 336)`;
              WORD_RULE `word_add (word_sub base (word 16)) (word 336):int32=word_add base (word 320)`]);;

let MLDSA_NATIVE_POLY_CHALLENGE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_CHALLENGE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let pc = `pc:num` and poly = `poly:int32` and seed = `seed:int32` and challenge = `challenge:num` in
  let exec = MLDSA44_CHALLENGE_EXEC in
  let addr off = if off=0 then `base:int32` else
    vsubst[mk_small_numeral off,`off:num`] `word_add base (word off):int32` in
  let subtract off len = WORD_RULE(vsubst[addr off,`addr:int32`;mk_small_numeral len,`len:num`;
    addr(off-len),`result:int32`] `word_sub addr (word len):int32 = result`) in
  let base_rules = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES] in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let saved_registers = map (fun idx -> mk_var("S"^string_of_int idx^"_init",`:int32`)) (0--8) in
  let saved = mk_abs(`i:num`,list_mk_icomb "EL" [`i:num`;mk_list(saved_registers,`:int32`)]) in
  let regs = map (fun idx -> parse_term("S"^string_of_int idx)) (0--8) in
  let state j = mk_var("s"^string_of_int j,`:riscvstate`) in
  let first_state = prove
   (`!challenge. mldsa_rv32_challenge44_state challenge 0 =
                 keccak_f1600(mld_shake256_state 32 challenge)`,
    REWRITE_TAC[mldsa_rv32_challenge44_state;ADD_CLAUSES;num_CONV `1`;keccak_squeeze]) in
  let first_bytes = REWRITE_RULE[ARITH_RULE `8*136=1088`]
    (MP (SPECL [`32`;challenge;`136`] MLDSA_SHAKE256_FIRST_OUTPUT) (ARITH_RULE `136<=136`)) in
  let events j = mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state j) in
  let witness lab th = X_CHOOSE_THEN (mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let ext_args th = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] th) in
  let normalize n = CONV_RULE(DEPTH_CONV EL_CONV) o BETA_RULE o
    CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE base_rules o REWRITE_RULE
    (map (subtract 752) [4;8;12;16;20;24;28;32;36;40;416;752] @ [subtract n 16;subtract n 320;
     C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE;mldsa_rv32_challenge44_frame;
     mldsa_rv32_challenge44_bounds;LET_DEF;LET_END_DEF]) in
  let layout = ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
    REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let specialise lab n th = MP_TAC(normalize n th) THEN ANTS_TAC THENL [layout;DISCH_THEN(witness lab)] in
  let call lab n j args =
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state(j-1)) THEN
    FIRST_ASSUM(fun ev ->
      if not(is_eq(concl ev) && lhs(concl ev)=events(j-1)) then failwith "events";
      REMOVE_THEN lab (MP_TAC o normalize n o REWRITE_RULE[ev] o SPECL(events(j-1)::args))) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let apply n =
    USE_THEN "first" (specialise "first_block" n o SPECL [pc;addr n;seed;`mc:int32`;`rb:int32`]) THEN
    USE_THEN "zero" (specialise "zeros" n o SPECL [pc;addr n;poly;`mc:int32`;`rb:int32`]) THEN
    specialise "loop" n (SPECL [pc;addr n;poly;challenge] MLDSA44_CHALLENGE_LOOP) THEN
    USE_THEN "return" (specialise "finish" n o SPECL
       [pc;addr n;addr 752;`ra:int32`;`mc:int32`;`rb:int32`]) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports regs THEN
    MP_TAC(normalize n (SPECL ([pc;addr 752;poly;seed;`ra:int32`;`e:(32 address_uarch_event)list`] @ saved_registers)
      MLDSA44_CHALLENGE_ENTRY)) THEN
    ANTS_TAC THENL [layout;ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAP;APPEND]) THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE(map (subtract 752) [4;8;12;16;20;24;28;32;36;40])) THEN
    call "first_block" n 2 [challenge] THEN
    ABBREV_TAC(vsubst[addr(n+224),`buf:int32`] `lo = read(memory :> bytes32 buf) (s2:riscvstate)`) THEN
    ABBREV_TAC(vsubst[addr(n+228),`buf:int32`] `hi = read(memory :> bytes32 buf) (s2:riscvstate)`) THEN
    MP_TAC(REWRITE_RULE base_rules (SPECL [state 2;addr(n+224);challenge] MLDSA44_CHALLENGE_SIGNS_FROM_BLOCK)) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    call "zeros" n 3 [`lo:int32`;`hi:int32`] THEN
    SUBGOAL_THEN (vsubst[addr n,`sp:int32`] `mldsa_rv32_challenge44_invariant sp poly challenge 0 s3`) ASSUME_TAC THENL
     [REWRITE_TAC(base_rules @ [mldsa_rv32_challenge44_invariant;LET_DEF;LET_END_DEF;
        mld_poly_challenge_step;BITBLAST_RULE `word_ushr (v:int64) 0=v`;FST;SND;KECCAK_READ_STATE;
        ARITH_RULE `7 DIV 136=0 /\ 7 MOD 136=7`;first_state;SYM first_bytes]) THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_SIMP_TAC[MLDSA44_CHALLENGE_ZERO_COEFFS]; ALL_TAC] THEN
    call "loop" n 4 imports THEN
    SUBGOAL_THEN (rhs(concl(DEPTH_CONV BETA_CONV
      (vsubst[saved,`saved:num->int32`;addr 752,`incoming:int32`]
       `!i. i<9 ==> read(memory :> bytes32(word_sub incoming (word(8+4*i)))) (s4:riscvstate) = saved i`))))
      ASSUME_TAC THENL
     [CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      REWRITE_TAC(map (subtract 752) [8;12;16;20;24;28;32;36;40]) THEN
      CONV_TAC(DEPTH_CONV EL_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    call "finish" n 5 [saved] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun ext ->
    LABEL_TAC "first" (ext_args MLDSA44_CHALLENGE_FIRST_BLOCK ext) THEN
    LABEL_TAC "zero" (ext_args MLDSA44_CHALLENGE_ZERO_POLY ext) THEN
    LABEL_TAC "return" (ext_args MLDSA44_CHALLENGE_RETURN ext)) THEN
  MAP_EVERY X_GEN_TAC [poly;seed;challenge;pc] THEN WORD_FORALL_OFFSET_TAC 752 THEN
  X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN REWRITE_TAC(C_ARGUMENTS::MAYCHANGE_REGS_PERMITTED_BY_ABI::ALL::ALLPAIRS::
        NONOVERLAPPING_CLAUSES::subtract 752 752::base_rules) THEN
  STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  DISJ_CASES_THEN ASSUME_TAC (MATCH_MP (SPEC `base:int32` MLDSA44_CHALLENGE_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`))
  THENL [apply 336;apply 320]);;
