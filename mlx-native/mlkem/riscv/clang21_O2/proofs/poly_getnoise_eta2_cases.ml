(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_eta2_seed_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256_32_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_NOISE_ETA2_CASE_RULE ?(mode=Dec_joint) symbol pad stmt seed =
  let safe = mode=Dec_safety and functional = mode=Dec_functional in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol and total = 848+pad in
  let ptr i = vsubst[mk_small_numeral i,`i:num`] `word_add base (word i):int32` in
  let work = ptr 592 and top = ptr total and buf = ptr 656 in
  let outer,b = strip_forall stmt in let lib,ex = dest_imp b in
  let f,inner = dest_exists ex in let args,c = strip_forall inner in
  let align p = mk_comb(`aligned 32:int32->bool`,p) in
  let at = vsubst[top,`sp:int32`] in
  let back = WORD_RULE `word_sub (word_add x y) y:int32=x` in
  let eval = REWRITE_CONV[LET_DEF;LET_END_DEF;back] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let c = rhs(concl(eval(subst[(if pad=0 then `T` else `F`),align top] (rhs(concl(eval(at c))))))) in
  let req,ens = dest_imp c in
  let args = map(fun x -> if x=`sp:int32` then `base:int32` else x) args in
  let tr p = list_mk_comb(f,[`r:int32`;`seed:int32`;`pc:num`;p;`ra:int32`]) in
  let case = mk_imp(mk_conj(align work,req),subst[tr `base:int32`,tr top] ens) in
  let claim = list_mk_forall(outer,mk_imp(lib,mk_exists(f,list_mk_forall(args,case)))) in
  let mask = prove(vsubst[ptr(592+pad),`before:int32`;work,`after:int32`]
    `aligned 32 (after:int32) ==> word_and before (word 4294967264) = after`,
    REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
  let off = WORD_RULE(vsubst[top,`entrysp:int32`;ptr(592+pad),`raw:int32`]
              `word_sub entrysp (word 256):int32=raw`) in
  let simpl = [off;back;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] in
  let norm = REWRITE_CONV simpl THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let restore i = RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state i) in
  let wipe i = RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` i THEN restore i THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET o
                check(free_in (state i) o concl)) THEN
    RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @ [`pc:num`;`read A0 s`;`word 0:int32`;`read A2 s`;`read RA s`]) (i+1) in
  let inp = `APPEND sd [word_zx(nonce:int32):byte]` in
  let nums = [LENGTH_APPEND;LENGTH;ADD_CLAUSES;LENGTH_LIST_OF_SEQ;LET_DEF;LET_END_DEF] @ simpl in
  let shake_rule,wipe_rule = match mode with
    | Dec_joint -> MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL,MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL
    | Dec_functional -> MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT,MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
    | Dec_safety -> MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE,MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE in
  prove(rv32_noise_eta2_observe mode claim, REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    bind "shake" (MATCH_MP(SPEC_ALL shake_rule) h) THEN
    bind "wipe" (MATCH_MP(SPEC_ALL wipe_rule) h)) THEN
    bind "seedtrace" seed THEN bind "cbd" MLKEM_NATIVE_POLY_CBD2_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY(fun r -> ENSURES_PRESERVED_TAC ("saved_"^name_of r) r) [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`] MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    SUBGOAL_THEN(mk_comb(`aligned 16:int32->bool`,work)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--13) THEN normal THEN FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP mask th])) THEN
    RV32_IMAGE_STEPS_TAC exec [14] THEN normal THEN
    ABBREV_TAC `v = read(memory :> bytes256 seed) s14` THEN
    (if safe then ALL_TAC else SUBGOAL_THEN `val(v:int256) = num_of_bytelist sd` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE]; ALL_TAC]) THEN
    RV32_RANDOM_CALL_TAC ~simps:simpl exec "seedtrace" [`read events s`;work;`seed:int32`;`v:int256`;`nonce:int32`;`pc:num`] 15 THEN
    RV32_IMAGE_STEPS_TAC exec (16--22) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_shake256):int32` 23 THEN restore 23 THEN normal THEN
    (if safe then ALL_TAC else SUBGOAL_THEN (vsubst[work,`w:int32`] `read(memory :> bytes(w,33)) s23 = num_of_bytelist(APPEND sd [word_zx(nonce:int32):byte])`) ASSUME_TAC THENL
     [MP_TAC(SPECL [work;`sd:byte list`;`val(word_zx(nonce:int32):byte)`;`s23:riscvstate`] RV32_KEYPAIR_HASH_INPUT) THEN REWRITE_TAC[WORD_VAL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC norm THEN ASM_REWRITE_TAC[];ALL_TAC]) THEN
    RV32_RANDOM_CALL_TAC ~simps:nums exec "shake" ((if functional then [] else [`read events s`]) @ [buf;work;(if safe then `33` else inp);`pc:num`;`mc:num`;`mr:num`;work;`read RA s`]) 24 THEN
    RV32_IMAGE_STEPS_TAC exec (25--27) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_cbd2):int32` 28 THEN restore 28 THEN normal THEN
    (if safe then X_CHOOSE_THEN `stream:byte list` STRIP_ASSUME_TAC (SPECL[`s28:riscvstate`;buf;`128`] RV32_RANDOM_BYTES) else ALL_TAC) THEN
    RV32_RANDOM_CALL_TAC ~simps:nums exec "cbd" [`read events s`;`r:int32`;buf;(if safe then `stream:byte list` else `list_of_seq (shake256 (APPEND sd [word_zx(nonce:int32):byte])) 128`);`pc:num`;
       `mc:num`;`val(mf:int32)`;`mr:num`;`read RA s`] 29 THEN
    RV32_IMAGE_STEPS_TAC exec (30--33) THEN wipe 34 THEN RV32_IMAGE_STEPS_TAC exec (36--39) THEN wipe 40 THEN
    RV32_IMAGE_STEPS_TAC exec (42--54) THEN normal THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[mlkem_prf] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
       EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;
