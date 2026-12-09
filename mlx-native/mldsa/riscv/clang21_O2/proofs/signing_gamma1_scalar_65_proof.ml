(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_scalar_65_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  let exec=MLDSA_SIGNING_EXEC "sign_gamma1_scalar_65"
    (layout_range "mldsa65_poly_uniform_gamma1") in
  let n=mk_small_numeral and pc=`pc:num` and msg=`seed+2 EXP 512*val(nonce:int16)` in
  let args=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let ev j=mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,st j) in
  let addr ofs=if ofs=0 then `base:int32` else vsubst[n ofs,`ofs:num`] `word_add base (word ofs):int32` in
  let sub ofs size=WORD_RULE(vsubst[addr ofs,`p:int32`;n size,`size:num`;addr(ofs-size),`r:int32`] `word_sub p (word size):int32=r`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES;LET_DEF;LET_END_DEF;WORD_SUB_0] in
  let norm=CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV) o REWRITE_RULE ar in
  let wit lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let layout=ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let plt got lab xs j=
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(j-1)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP got) THEN MLDSA_SIGNING_CALL_TAC exec lab xs j in
  let clear state dst len=
    SUBGOAL_THEN (vsubst[dst,`p:int32`;n len,`len:num`;st state,`s:riscvstate`] `read(memory :> bytes(p,len)) s=0`)
      ASSUME_TAC THENL [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN RULE_ASSUM_TAC norm THEN ASM_REWRITE_TAC ar;ALL_TAC] in
  let apply k=
    let seedbuf=addr(k+224) and buf=addr(k+320) and ctx=addr(k+16) in
    SUBGOAL_THEN (mk_comb(`aligned 16:int32->bool`,addr k)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    USE_THEN "shake" (MP_TAC o REWRITE_RULE[sub k 320] o SPECL[addr k;pc]) THEN ANTS_TAC THENL [layout;DISCH_THEN(wit "blocks")] THEN
    MP_TAC(SPECL[`d:int32`;buf;pc] MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_DECODE) THEN
    ANTS_TAC THENL [layout;DISCH_THEN(wit "decoded")] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports:args [`S0`;`S1`;`S2`;`S3`] THEN
    RV32_IMAGE_STEPS_TAC exec (1--14) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 15 THEN
    plt MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY "copy" [`read events s`;pc;seedbuf;`src:int32`;`word 64:int32`;`seed:num`;`read RA s`] 16 THEN
    RV32_IMAGE_STEPS_TAC exec [17] THEN
    let input=vsubst[seedbuf,`p:int32`;msg,`M:num`] `read(memory :> bytes(p,66)) s17=M` in
    SUBGOAL_THEN input ASSUME_TAC THENL
     [REWRITE_TAC[MLDSA_SIGNING_GAMMA1_INPUT] THEN REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[BITBLAST_RULE `word_zx(word_zx(n:int16):int32):int16=n`];ALL_TAC] THEN
    MP_TAC(ISPECL[seedbuf;`66`;`read memory (s17:riscvstate)`] READ_BYTES_BOUND) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*66=528`] THEN DISCH_TAC THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st 17) THEN
    REMOVE_THEN "blocks" (MP_TAC o norm o REWRITE_RULE[sub k 320;MAYCHANGE_REGS_PERMITTED_BY_ABI] o SPECL[ev 17;msg;`mc:int32`;`rb:int32`]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s18" THEN
    RV32_IMAGE_STEPS_TAC exec (19--22) THEN
    FIRST_ASSUM(fun h->ASSUME_TAC(norm(MATCH_MP(SPECL[st 22;buf;msg] MLDSA_SIGNING_GAMMA1_READ_640) h))) THEN
    REMOVE_THEN "decoded" (MP_TAC o norm o REWRITE_RULE[MAYCHANGE_REGS_PERMITTED_BY_ABI] o
      SPECL[ev 22;list_mk_icomb "mld_shake256_stream" [`66`;msg]]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s23" THEN
    RV32_IMAGE_STEPS_TAC exec [24;25] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_release):int32` 26 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(ar@[sub k 16]) exec "release" [`read events s`;ctx;pc;`mc:int32`;`rb:int32`;addr k;`read RA s`] 27 THEN
    clear 27 ctx 208 THEN
    let fill first jump p len=
      RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` jump THEN
      plt MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET "fill" [`read events s`;pc;p;`word 0:int32`;mk_icomb(`word:num->int32`,n len);`read RA s`] (jump+1) THEN
      clear (jump+1) p len in
    fill 28 32 buf 680 THEN fill 34 39 seedbuf 66 THEN RV32_IMAGE_STEPS_TAC exec (41--48) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(mld_poly_uniform_gamma1_19::ar) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    wit "copy" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) (CONJUNCT1 h)) THEN
    wit "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) (CONJUNCT2 h)) THEN
    wit "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) (CONJUNCT2 h)) THEN
    LABEL_TAC "shake" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_SCALAR_SHAKE) (CONJUNCT2 h))) THEN
  MAP_EVERY X_GEN_TAC [`d:int32`;`src:int32`;pc] THEN WORD_FORALL_OFFSET_TAC 1360 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  REWRITE_TAC(ar@[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;sub 1360 1360;sub 1360 1024]) THEN
  STRIP_TAC THEN MP_TAC(SPEC `word_sub base (word 16):int32` MLDSA_UNIFORM_LOCAL_SP) THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub base (word 16)) (word 352):int32=word_add base (word 336)`;
              WORD_RULE `word_add (word_sub base (word 16)) (word 336):int32=word_add base (word 320)`] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [apply 336;apply 320]);;
