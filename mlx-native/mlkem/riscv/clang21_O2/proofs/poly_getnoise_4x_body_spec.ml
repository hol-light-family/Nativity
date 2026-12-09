(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_tags_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_cbd_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_spec.ml";;

let RV32_STREAM_PREFIX_STMT =
 `!h:num->byte. !m n. m <= n ==>
     num_of_bytelist(list_of_seq h n) MOD 2 EXP (8*m) =
     num_of_bytelist(list_of_seq h m)`;;

let RV32_STREAM_PREFIX = assume_spec RV32_STREAM_PREFIX_STMT;;

let RV32_SHAKE_PREFIX_STMT =
 `!s:riscvstate a (h:num->byte) m n. m <= n /\
    read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq h n)
    ==> read(memory :> bytes(a,m)) s = num_of_bytelist(list_of_seq h m)`;;

let RV32_SHAKE_PREFIX = assume_spec RV32_SHAKE_PREFIX_STMT;;


needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;

let RV32_NOISE_SNAPSHOT_STMT =
 `!(s:riscvstate) p n. num_of_bytelist(bytelist_of_num n (read(memory :> bytes(p,n)) s)) =
                       read(memory :> bytes(p,n)) s`;;

let RV32_NOISE_SNAPSHOT = assume_spec RV32_NOISE_SNAPSHOT_STMT;;

let RV32_NOISE_BODY_RULE ?(functional=false) ?(safe=false) symbol size mixed skip tags cbd =
  let n = mk_small_numeral and entry = layout symbol in
  let total = 288+4*size and lanes = if skip then 0--2 else 0--3 in
  let eta j = if size=128 || (mixed && j>=2) then 2 else 3 in
  let r j = mk_var("r"^string_of_int j,`:int32`) in
  let src = `\j. word_add sp (word(32+64*j)):int32`
  and stream = vsubst[n size,`size:num`] `\j. word_add sp (word(288+size*j)):int32`
  and inp = `\j. APPEND sd [word_zx ((nonce:num->int32) j)]:byte list` in
  let data = vsubst[n(if size=128 then 2 else 3),`eta1:num`;(if mixed then `T` else `F`),`mixed:bool`]
    `\j. mlkem_prf (if mixed /\ 2 <= j then 2 else eta1) sd (word_zx((nonce:num->int32) j))` in
  let snapshot = vsubst[n size,`size:num`;n(if size=128 then 2 else 3),`eta:num`; (if mixed then `T` else `F`),`mixed:bool`]
    `\j. let count = if mixed /\ 2<=j then 128 else 64*eta in
         bytelist_of_num count (read(memory :> bytes(word_add sp (word(288+size*j)),count)) (s2:riscvstate))` in
  let regs = map r (0--3) in
  let cells = map (fun j -> vsubst[r j,`p:int32`] `memory :> bytes(p:int32,512)`) lanes in
  let stackcell = vsubst[n(total+1792),`len:num`] `memory :> bytes(word_sub sp (word 1792),len)` in
  let writes = mk_list(map (fun j -> mk_pair(r j,`512`)) lanes,`:int32#num`) in
  let outputs = list_mk_conj(map (fun j -> vsubst[r j,`r:int32`;n(eta j),`eta:num`;n j,`j:num`]
    `!i. i < 256 ==> let x = ival(read(memory :> bytes16(word_add r (word(2*i)))) s) in
      (x == coeff i (mlkem_cbd eta (mlkem_prf eta sd (word_zx((nonce:num->int32) j))))) (mod &3329) /\
      abs x <= &eta`) lanes) in
  let at = vsubst[n(entry+0x1c4),`first:num`;n(entry+(if mixed then 0x2a4 else 0x2a0)),`last:num`;
    n(total+1792),`len:num`;writes,`writes:(int32#num)list`;mk_abs(`s:riscvstate`,outputs),`OUTPUT:riscvstate->bool`;
    list_mk_conj(map(fun j -> mk_comb(`aligned 2:int32->bool`,r j)) lanes),`ALIGN:bool`;
    (if skip then `r3 = word 0:int32` else if mixed then `T` else `~(r3 = word 0:int32)`),`TEST:bool`;
    r(if mixed then 2 else 3),`s2init:int32`;r(if mixed then 3 else 2),`spill:int32`;
    mk_list(stackcell::cells,`:(riscvstate,num)component`),`cells:((riscvstate,num)component)list`] in
  let contract = at
   `let frame = word_sub sp (word 1792),len in
    TEST /\ aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 32 sp /\ aligned 4 (mf:int32) /\ aligned 4 (mc:int32) /\ LENGTH (sd:byte list) = 32 /\ ALIGN /\
    PAIRWISE nonoverlapping (CONS frame writes) /\
    ALLPAIRS nonoverlapping (CONS frame writes) [seed,32;word pc,libmlkem_size;ea,el]
    ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
            read PC s = word(pc+first) /\ read SP s = sp /\ read S8 s = seed /\
            read S4 s = r0 /\ read S3 s = r1 /\ read S2 s = s2init /\
            read(memory :> bytes32(word_add sp (word 28))) s = spill /\
            read S7 s = nonce 0 /\ read S6 s = nonce 1 /\ read S5 s = nonce 2 /\ read S1 s = nonce 3 /\
            read(memory :> bytes(word_add sp (word 32),32)) s = num_of_bytelist sd /\
            read(memory :> bytes(seed,32)) s = num_of_bytelist sd /\ read(memory :> bytes(ea,el)) s = ev /\
            read events s = e)
       (\s. read PC s = word(pc+last) /\ OUTPUT s /\
            (?es. read events s = APPEND es e /\ es = f r0 r1 (r2:int32) (r3:int32) seed sp pc /\
                  memaccess_inbounds es (APPEND writes [seed,32;frame;ea,el;word(pc+got_memset),4;
                    word(pc+got_memcpy),4;word(pc+rodata_mlk_KeccakF_RoundConstants),192]) (CONS frame writes)))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S5;S6;S7;S8;S9;S10;S11] ,,
        MAYCHANGE (cells:((riscvstate,num)component)list))` in
  let ext = `memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev` in
  let f = find (fun v -> fst(dest_var v)="f") (frees contract) in
  let stmt = list_mk_forall([`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`],mk_imp(ext,
    mk_exists(f,list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`]@regs@
      [`seed:int32`;`sd:byte list`;`nonce:num->int32`;`pc:num`;`mr:num`],contract)))) in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let prepare = REWRITE_RULE[LET_DEF;LET_END_DEF;MAP;APPEND;RV32_FORALL_FOUR;mlkem_prf] in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let rebase = SUBGOAL_THEN `?lo:int32. sp = word_add lo (word 1792)`
      (X_CHOOSE_THEN `lo:int32` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `word_sub sp (word 1792):int32` THEN CONV_TAC WORD_RULE;
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub (word_add x y) y:int32 = x`]) THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int32 = x`] THEN
      RULE_ASSUM_TAC(CONV_RULE norm) THEN CONV_TAC norm] in
  prove((if functional then dec_correct_stmt stmt else if safe then dec_safe_stmt stmt [] (fun q -> [hd q;last q]) else stmt),
    REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      bind "shake" (MATCH_MP (SPEC_ALL (if functional then MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT else if safe then MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE else MLKEM_NATIVE_SHAKE256X4_NOISE_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) lib) THEN
      bind "tags" (MATCH_MP (SPEC_ALL tags) (CONJUNCT2 lib))) THEN bind "sample" cbd THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;ALL;ALLPAIRS;PAIRWISE;APPEND;NONOVERLAPPING_CLAUSES;
                MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_RANDOM_CALL_TAC exec "tags" ((if functional then [] else [`read events s`]) @ [`sp:int32`;`seed:int32`;`sd:byte list`;`nonce:num->int32`;
                                      `pc:num`;`val(mf:int32)`;`mr:num`]) 1 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    USE_THEN "shake" (MP_TAC o CONV_RULE norm o prepare o RV32_KEYPAIR_BLOCK_SPEC `s1:riscvstate` ([stream;src] @ (if safe then [] else [inp]) @ [n size;
                                              `pc:num`;`mr:num`;`sp:int32`;`read RA s1`])) THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32 = 4294967296`); LENGTH_APPEND;LENGTH;ALL;ALLPAIRS;
                    PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
        ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
    (if mixed && not safe then MAP_EVERY (fun j ->
      let y = vsubst[n j,`j:num`] `shake256(APPEND sd [word_zx((nonce:num->int32) j)])` in
      MP_TAC(CONV_RULE norm (SPECL[`s2:riscvstate`;mk_comb(stream,n j);y;`128`;`192`] RV32_SHAKE_PREFIX)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) [2;3] else ALL_TAC) THEN
    USE_THEN "sample" (MP_TAC o CONV_RULE norm o prepare o SPECL
       ([`read events s2`;`sp:int32`]@regs@[(if safe then snapshot else data);`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`])) THEN
    ASM_REWRITE_TAC[GSYM (ARITH_RULE `2 EXP 32 = 4294967296`); LENGTH_LIST_OF_SEQ; LENGTH_BYTELIST_OF_NUM; RV32_NOISE_SNAPSHOT; ALL;ALLPAIRS;PAIRWISE;
                    NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    RISCV_BIGSTEP_TAC exec "s3" THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[mlkem_prf] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
        EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN
      CONJ_TAC THENL [UNIFY_REFL_TAC; rebase THEN REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN
       REPEAT CONJ_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC];
      rebase THEN MONOTONE_MAYCHANGE_TAC]);;

let MLKEM512_NOISE4_BODY = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false false
  MLKEM512_NOISE4_TAGS MLKEM512_NOISE4_CBD);;

let MLKEM512_NOISE4_BODY_THREE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem512_poly_getnoise_eta1_4x" 192 false true
  MLKEM512_NOISE4_TAGS MLKEM512_NOISE4_CBD_THREE);;

let MLKEM768_NOISE4_BODY = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false false
  MLKEM768_NOISE4_TAGS MLKEM768_NOISE4_CBD);;

let MLKEM768_NOISE4_BODY_THREE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem768_poly_getnoise_eta1_4x" 128 false true
  MLKEM768_NOISE4_TAGS MLKEM768_NOISE4_CBD_THREE);;

let MLKEM1024_NOISE4_BODY = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false false
  MLKEM1024_NOISE4_TAGS MLKEM1024_NOISE4_CBD);;

let MLKEM1024_NOISE4_BODY_THREE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem1024_poly_getnoise_eta1_4x" 128 false true
  MLKEM1024_NOISE4_TAGS MLKEM1024_NOISE4_CBD_THREE);;

let MLKEM512_NOISE1122_BODY = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE "mlkem512_poly_getnoise_eta1122_4x" 192 true false
  MLKEM512_NOISE1122_TAGS MLKEM512_NOISE1122_CBD);;
