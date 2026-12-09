(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_body_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_seed_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_enc_frame.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;

let RV32_NOISE_LANES_STMT =
 `!P Q. (!j i. j < 4 /\ Q j /\ i < 256 ==> P j i) <=>
          (!j. j < 4 ==> Q j ==> !i. i < 256 ==> P j i)`;;

let RV32_NOISE_LANES = assume_spec RV32_NOISE_LANES_STMT;;

let rv32_noise_case_stmt stmt local pad mixed skip =
  let outer,b = strip_forall stmt in let lib,ex = dest_imp b in
  let f,inner = dest_exists ex in let _,c = strip_forall inner in
  let total = 1792+local+pad and n = mk_small_numeral in
  let ptr j = vsubst[n j,`off:num`] `word_add base (word off):int32` in
  let top = ptr total and regs = map (fun j -> mk_var("r"^string_of_int j,`:int32`)) (0--3) in
  let out = `\j:num. if j=0 then r0 else if j=1 then r1 else if j=2 then r2 else r3:int32` in
  let flag = if skip then `r3 = word 0:int32` else if mixed then `T` else `~(r3 = word 0:int32)` in
  let reduce = REWRITE_CONV[LET_DEF;LET_END_DEF;RV32_NOISE_LANES;RV32_FORALL_FOUR;APPEND;MAP] THENC
               DEPTH_CONV WORD_NUM_RED_CONV in
  let c = rhs(concl(reduce (vsubst[top,`sp:int32`;out,`out:num->int32`] c))) in
  let aligned_top = mk_comb(`aligned 32:int32->bool`,top) in
  let c = subst[(if pad=0 then `T` else `F`),aligned_top;
                (if skip then `T` else `F`),`r3 = word 0:int32`] c in
  let norm = REWRITE_CONV[WORD_RULE `word_sub (word_add x y) y:int32 = x`] THENC
             DEPTH_CONV WORD_NUM_RED_CONV in
  let req,ens = dest_imp(rhs(concl(norm c))) in
  let actual = list_mk_comb(f,regs@[`seed:int32`;`pc:num`;top;`ra:int32`]) in
  let witness = list_mk_comb(f,regs@[`seed:int32`;`pc:num`;`base:int32`;`ra:int32`]) in
  let case = mk_imp(list_mk_conj[`aligned 32 (base:int32)`;flag;req],subst[witness,actual] ens) in
  let args = [`e:(32 address_uarch_event)list`]@regs@[`seed:int32`;`sd:byte list`;
                `nonce:num->int32`;`pc:num`;`mr:num`;`base:int32`;`ra:int32`] in
  list_mk_forall(outer,mk_imp(lib,mk_exists(f,list_mk_forall(args,case))));;

let RV32_NOISE_CASE_RULE ?(functional=false) ?(safe=false) symbol local pad mixed skip stmt seed body =
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let total = 1792+local+pad and n = mk_small_numeral in
  let ptr j = vsubst[n j,`off:num`] `word_add base (word off):int32` in
  let work = ptr 1792 and top = ptr total in
  let regs = map (fun j -> mk_var("r"^string_of_int j,`:int32`)) (0--3) in
  let sv = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] in
  let mask = prove(vsubst[n(1792+pad),`before:num`]
     `!base:int32. aligned 32 base ==>
       word_and (word_add base (word before)) (word 4294967264) = word_add base (word 1792)`,
    REWRITE_TAC[CHECKPK_ALIGNED_16_32] THEN BITBLAST_TAC) in
  let back d j = WORD_RULE(vsubst[n d,`d:num`;n j,`j:num`;n(d-j),`result:num`]
    `word_sub (word_add x (word d)) (word j):int32 = word_add x (word result)`) in
  let simpl = [WORD_RULE `word_sub (word_add x y) y:int32 = x`;back total local;WORD_ADD_0;
               GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let norm = REWRITE_CONV simpl THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let normal = RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let state i = mk_var("s"^string_of_int i,`:riscvstate`) in
  let wipe i =
    let s = state i in
    RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` i THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET o
                check(free_in s o concl)) THEN
    RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @ [`pc:num`;`read A0 s`;`word 0:int32`;
                                      `read A2 s`;`read RA s`]) (i+1) in
  let wipe1 = if mixed then 31 else 32 in
  let wipe2 = wipe1 + (if mixed then 6 else 7) in
  let claim = rv32_noise_case_stmt stmt local pad mixed skip in
  prove((if functional then dec_correct_stmt claim else if safe then dec_safe_stmt claim [] (fun q -> [hd q;last q]) else claim), REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      bind "body" (MATCH_MP(SPEC_ALL body) lib) THEN
      bind "wipe" (MATCH_MP(SPEC_ALL (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) (CONJUNCT1 lib))) THEN
    bind "seed_trace" seed THEN RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;
                                    MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("saved_"^name_of c) c) sv THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(`aligned 16:int32->bool`,work)) ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--16) THEN normal THEN FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP mask th])) THEN
    RV32_IMAGE_STEPS_TAC exec (17--24) THEN normal THEN
    ABBREV_TAC `v = read(memory :> bytes256 seed) s24` THEN
    SUBGOAL_THEN `val(v:int256) = num_of_bytelist sd` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE]; ALL_TAC] THEN
    RV32_RANDOM_CALL_TAC ~simps:simpl exec "seed_trace"
      [`read events s`;work;top;`seed:int32`;`v:int256`;`(nonce:num->int32) 3`;`pc:num`] 25 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state 25) THEN
    normal THEN SUBGOAL_THEN (vsubst[ptr 1824,`dest:int32`]
      `read(memory :> bytes(dest,32)) s25 = num_of_bytelist sd`) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RV32_KEYPAIR_SEED_VALUE] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "body" (MP_TAC o CONV_RULE norm o RV32_KEYPAIR_BLOCK_SPEC `s25:riscvstate` ([work]@regs@
      [`seed:int32`;`sd:byte list`;`nonce:num->int32`;`pc:num`;`mr:num`])) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32 = 4294967296`)] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    RISCV_BIGSTEP_TAC exec "s26" THEN RV32_IMAGE_STEPS_TAC exec (27--(wipe1-1)) THEN wipe wipe1 THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe1+2)--(wipe2-1)) THEN wipe wipe2 THEN
    RV32_IMAGE_STEPS_TAC exec ((wipe2+2)--(wipe2+17)) THEN normal THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;
