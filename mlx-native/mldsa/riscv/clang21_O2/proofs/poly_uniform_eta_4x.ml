(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_x4_initial_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_blocks_spec.ml";;

(* The fourth byte nonce is passed on the incoming stack. The trace
   witness precedes both the 64-byte seed and all four nonces. *)
let mldsa_rv32_poly_uniform_eta_4x level eta entry exit seeds shake reject =
  let short=eta=2 and num=mk_small_numeral in
  let frame=if short then 1920 else 2432 and buflen=if short then 640 else 1152 in
  let depth=frame+352 in
  let bind=vsubst[num entry,`entry:num`;num eta,`eta:num`;num frame,`frame:num`;num depth,`depth:num`;num buflen,`buflen:num`] in
  let stmt=bind `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !d src (D:num->bool list) pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ (!j. j<4 ==> aligned 4 (d j)) /\
    PAIRWISE nonoverlapping [word_sub stackpointer (word depth),depth;d 0,1024;d 1,1024;d 2,1024;d 3,1024] /\
    nonoverlapping (word_sub stackpointer (word depth),depth) (src,64) /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word depth),depth;d 0,1024;d 1,1024;d 2,1024;d 3,1024]
                            [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e seed (nonce:num->byte) rb.
      (!j. j<4 ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (seed+2 EXP 512*val(nonce j))) /\
        mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (seed+2 EXP 512*val(nonce j)))=D j) ==>
      ensures riscv
       (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
            read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
            C_ARGUMENTS [d 0;d 1;d 2;d 3;src;word_zx(nonce 0);word_zx(nonce 1);word_zx(nonce 2)] s /\
            read(memory :> bytes32 stackpointer) s = word_zx(nonce 3) /\ read(memory :> bytes(src,64)) s = seed /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. let work = word_and (word_sub stackpointer (word frame)) (word 4294967264) in
            read PC s = ra /\
            (!j. j<4 ==> read(memory :> bytes(d j,1024)) s =
               num_of_wordlist(list_of_seq(mld_poly_uniform_eta eta seed (nonce j)) 256)) /\
            read(memory :> bytes(word_add work (word 32),800)) s = 0 /\
            read(memory :> bytes(word_add work (word 832),384)) s = 0 /\
            read(memory :> bytes(word_add work (word 1216),buflen)) s = 0 /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_sub stackpointer (word depth),depth;stackpointer,4;src,64;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
             [word_sub stackpointer (word depth),depth;d 0,1024;d 1,1024;d 2,1024;d 3,1024])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word depth),depth);
          memory :> bytes(d 0,1024);memory :> bytes(d 1,1024);memory :> bytes(d 2,1024);memory :> bytes(d 3,1024)])` in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta sampler ABI" in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_eta_sampler_"^string_of_int level) (entry,exit) in
  let nums = 0--3 and d=`d:num->int32` and pc=`pc:num` and src=`src:int32` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let addr k=vsubst[mk_small_numeral k,`k:num`] `word_add base (word k):int32` in
  let sub a b=WORD_RULE(vsubst[addr a,`a:int32`;mk_small_numeral b,`b:num`;addr(a-b),`r:int32`]
    `word_sub a (word b):int32=r`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES;LET_DEF;LET_END_DEF] in
  let lanes = DEPTH_CONV(fun t -> if is_forall t && rand(lhand(snd(dest_forall t)))=`4`
                         then EXPAND_CASES_CONV t else failwith "not a lane quantifier") in
  let flat=lanes THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm k=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE(ar@[sub k 336;sub k 16;KECCAK_READ_STATE;mldsa_rv32_eta_block;mldsa_rv32_eta_state;CONJUNCT1 keccak_squeeze;mld_poly_uniform_eta;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o CONV_RULE flat in
  let prep k label th=MP_TAC(norm k th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness label)] in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let big k name xs j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(j-1)) THEN
    REMOVE_THEN name (MP_TAC o norm k o SPECL xs) THEN ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let cleared k len state =
    let t = vsubst[addr k,`p:int32`;mk_small_numeral len,`len:num`;st state,`s:riscvstate`]
      `read(memory :> bytes(p,len)) s = 0` in
    SUBGOAL_THEN t ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let start=if short then 25 else 26 in
  let extseed=`\j:num. seed+2 EXP 512*val((nonce:num->byte) j)` in
  let pcstate n=list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st n] in
  let apply k =
    SUBGOAL_THEN(mk_comb(`aligned 16:int32->bool`,addr k)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    USE_THEN "seeds" (prep k "prepared" o SPECL[addr k;pc;src]) THEN
    USE_THEN "shake" (prep k "squeezed" o SPECL[addr k;pc]) THEN
    prep k "reject" (SPECL[addr k;pc;d;`D:num->bool list`] reject) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports (map(fun j->parse_term("S"^string_of_int j))(0--11)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--start) THEN
    big k "prepared" [pcstate start;`mf:int32`;`rb:int32`;`seed:num`;`nonce:num->byte`] (start+1) THEN
    big k "squeezed" [pcstate(start+1);extseed;`val(mc:int32)`;`val(rb:int32)`] (start+2) THEN
    big k "reject" ([extseed;pcstate(start+2)] @ imports) (start+3) THEN
    RV32_IMAGE_STEPS_TAC exec ((start+4)--(start+5)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_release):int32` (start+6) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(ar@[sub k 16]) exec "release"
      [`read events s`;addr(k+32);pc;`mc:int32`;`rb:int32`;addr k;`read RA s`] (start+7) THEN cleared (k+32) 800 (start+7) THEN
    (let wipe first jump =
       RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` jump THEN
       RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st jump) THEN
       FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
       MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;pc;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] (jump+1) in
     wipe (start+8) (start+13) THEN cleared (k+1216) buflen (start+14) THEN
     wipe (start+15) (start+20) THEN cleared (k+832) 384 (start+21)) THEN
    RV32_IMAGE_STEPS_TAC exec ((start+22)--(start+37)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[mld_poly_uniform_eta;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    LABEL_TAC "seeds" (MATCH_MP (SPEC_ALL seeds) (CONJUNCT1 h)) THEN
    LABEL_TAC "shake" (MATCH_MP (SPEC_ALL shake) (CONJUNCT2 h)) THEN
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) (CONJUNCT2 h)) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) (CONJUNCT2 h))) THEN
    MAP_EVERY X_GEN_TAC [d;src;`D:num->bool list`;pc] THEN WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;
      sub depth depth;sub depth frame;WORD_ADD_0;LET_DEF;LET_END_DEF] THEN CONV_TAC flat THEN
    MAP_EVERY(fun j->ABBREV_TAC(mk_eq(mk_var("p"^string_of_int j,`:int32`),mk_comb(d,num j)))) nums THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC (MATCH_MP(SPEC `base:int32` MLDSA_UNIFORM_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`)) THENL
      [apply 352;apply 336]);;
