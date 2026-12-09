(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_loop_65_87_spec.ml";;

let MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK_STMT =
 `!s:riscvstate a seedlen challenge.
    read(memory :> bytes(a,136)) s = num_of_bytelist(list_of_seq (mld_shake256_byte seedlen challenge) 136)
    ==> (word_join (read(memory :> bytes32(word_add a (word 4))) s)
                   (read(memory :> bytes32 a) s):int64) =
         mld_poly_challenge_signs(mld_shake256_byte seedlen challenge)`;;

let MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK = assume_spec MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK_STMT;;

let mldsa_sign_challenge_full_statement at =
  at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !poly seed challenge pc incoming ra (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 incoming /\ aligned 4 poly /\ aligned 4 mf /\ aligned 4 ra /\
    nonoverlapping (poly,1024) (word_sub incoming (word 752),752) /\
    ALLPAIRS nonoverlapping [poly,1024;word_sub incoming (word 752),752] [seed,challenge_seedlen;word pc,libmldsa_size;ea,el] /\
    mld_poly_challenge_terminates challenge_tau challenge_seedlen challenge
    ==> ?delta. !e. ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+sample_entry) /\ read SP s = incoming /\ read RA s = ra /\ C_ARGUMENTS [poly;seed] s /\
          read(memory :> bytes(seed,challenge_seedlen)) s = challenge /\ read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read SP s = incoming /\
          (!i. i<256 ==> read(memory :> bytes32(word_add poly (word(4*i)))) s = mld_poly_challenge challenge_tau challenge_seedlen challenge i) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [poly,1024;seed,challenge_seedlen;word_sub incoming (word 752),752;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                                   word(pc + got_memset),4;ea,el] [poly,1024;word_sub incoming (word 752),752])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(poly,1024);memory :> bytes(word_sub incoming (word 752),752)])`;;

let mldsa_sign_challenge_full at exec entry first zero loop finish = prove
 (mldsa_sign_challenge_full_statement at,
  let pc = `pc:num` and poly = `poly:int32` and seed = `seed:int32` and challenge = `challenge:num` in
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
   ((at `!challenge. mldsa_rv32_challenge_state challenge_seedlen challenge 0 =
                 keccak_f1600(mld_shake256_state challenge_seedlen challenge)`),
    REWRITE_TAC[mldsa_rv32_challenge_state;ADD_CLAUSES;num_CONV `1`;keccak_squeeze]) in
  let first_bytes = REWRITE_RULE[ARITH_RULE `8*136=1088`]
    (MP (SPECL [at `challenge_seedlen:num`;challenge;`136`] MLDSA_SHAKE256_FIRST_OUTPUT) (ARITH_RULE `136<=136`)) in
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
    specialise "loop" n (SPECL [pc;addr n;poly;challenge] loop) THEN
    USE_THEN "return" (specialise "finish" n o SPECL
       [pc;addr n;addr 752;`ra:int32`;`mc:int32`;`rb:int32`]) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports regs THEN
    MP_TAC(normalize n (SPECL ([pc;addr 752;poly;seed;`ra:int32`;`e:(32 address_uarch_event)list`] @ saved_registers)
      entry)) THEN
    ANTS_TAC THENL [layout;ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAP;APPEND]) THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE(map (subtract 752) [4;8;12;16;20;24;28;32;36;40])) THEN
    call "first_block" n 2 [challenge] THEN
    ABBREV_TAC(vsubst[addr(n+224),`buf:int32`] `lo = read(memory :> bytes32 buf) (s2:riscvstate)`) THEN
    ABBREV_TAC(vsubst[addr(n+228),`buf:int32`] `hi = read(memory :> bytes32 buf) (s2:riscvstate)`) THEN
    MP_TAC(REWRITE_RULE base_rules (SPECL [state 2;addr(n+224);at `challenge_seedlen:num`;challenge] MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK)) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    call "zeros" n 3 [`lo:int32`;`hi:int32`] THEN
    SUBGOAL_THEN (vsubst[addr n,`sp:int32`] (at `mldsa_rv32_challenge_invariant challenge_tau challenge_seedlen sp poly challenge 0 s3`)) ASSUME_TAC THENL
     [REWRITE_TAC(base_rules @ [mldsa_rv32_challenge_invariant;LET_DEF;LET_END_DEF;
        mld_poly_challenge_step;BITBLAST_RULE `word_ushr (v:int64) 0=v`;FST;SND;KECCAK_READ_STATE;
        ARITH_RULE `7 DIV 136=0 /\ 7 MOD 136=7`;ARITH_RULE (at `256-challenge_tau=challenge_start`);first_state;SYM first_bytes]) THEN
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
    LABEL_TAC "first" (ext_args first ext) THEN
    LABEL_TAC "zero" (ext_args zero ext) THEN
    LABEL_TAC "return" (ext_args finish ext)) THEN
  MAP_EVERY X_GEN_TAC [poly;seed;challenge;pc] THEN WORD_FORALL_OFFSET_TAC 752 THEN
  X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN REWRITE_TAC(C_ARGUMENTS::MAYCHANGE_REGS_PERMITTED_BY_ABI::ALL::ALLPAIRS::
        NONOVERLAPPING_CLAUSES::subtract 752 752::base_rules) THEN
  STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  DISJ_CASES_THEN ASSUME_TAC (MATCH_MP (SPEC `base:int32` MLDSA44_CHALLENGE_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`))
  THENL [apply 336;apply 320]);;

let mldsa_sign_challenge_image name entry tau seedlen =
  let at = mldsa_sign_challenge_layout entry tau seedlen in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+0x188) in
  let step = mldsa_sign_challenge_iteration at exec
    (mldsa_sign_challenge_refill at exec) (mldsa_sign_challenge_available at exec)
    (mldsa_sign_challenge_probe at exec) (mldsa_sign_challenge_accept at exec) in
  let stream = mldsa_sign_challenge_stream_iteration at exec mldsa_rv32_challenge_invariant step in
  let loop = mldsa_sign_challenge_loop at exec mldsa_rv32_challenge_invariant stream in
  mldsa_sign_challenge_full at exec (mldsa_sign_challenge_entry at exec)
    (mldsa_sign_challenge_first_block at exec) (mldsa_sign_challenge_zero at exec)
    loop (mldsa_sign_challenge_return at exec);;

let MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_sign_challenge_full_statement (mldsa_sign_challenge_layout
    (layout "mldsa65_poly_challenge") 49 48);;

let MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_challenge_image "mldsa65_poly_challenge" (layout "mldsa65_poly_challenge") 49 48);;

let MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_sign_challenge_full_statement (mldsa_sign_challenge_layout
    (layout "mldsa87_poly_challenge") 60 64);;

let MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_challenge_image "mldsa87_poly_challenge" (layout "mldsa87_poly_challenge") 60 64);;
