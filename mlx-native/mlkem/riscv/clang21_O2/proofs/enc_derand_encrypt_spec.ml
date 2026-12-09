(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_cases_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_512_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;

needs "mlkem/riscv/lib/enc_key_halves.ml";;

let enc_encrypt_inst k start ctbytes depth =
  vsubst (map (fun (n,name) -> mk_small_numeral n,mk_var(name,`:num`))
   [384*k,"packed"; 384*k+32,"pklen"; 384*k+64,"hout"; ctbytes,"ctlen"; depth,"depth";
    k,"k"; start,"start"; start+16,"hcall"; start+20,"hret"; start+36,"gcall"; start+40,"gret";
    start+60,"indcall"; start+64,"indret"; start+68,"branch"; start+72,"cont";
    start+88,"copycall"; start+92,"finish"; layout("mlkem" ^ string_of_int(256*k) ^ "_indcpa_enc"),"indcpa"]);;

let enc_encrypt_stmt at params = at(vsubst [lhs(concl params),`params:num#num#num#num#num`]
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
    ?f. !e ct ss pk ek m pc mr sp.
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 32 sp /\ aligned 4 mf /\ aligned 4 mc /\ LENGTH ek = pklen /\ LENGTH m = 32 /\
    ((k = 3 \/ k = 4) ==> nonoverlapping (word 0,1) (word_sub sp (word depth),depth)) /\
    (!i j. i < k /\ j < k ==> mlkem_samplentt_terminates
       (APPEND (mlkem_slice packed 32 ek) [word j; word i])) /\
    PAIRWISE nonoverlapping [ct,ctlen; ss,32; pk,pklen; word_add sp (word pklen),64;
                              word_add sp (word 32),64; word_sub sp (word depth),depth] /\
    ALLPAIRS nonoverlapping [ct,ctlen; ss,32; word_add sp (word pklen),64;
                              word_add sp (word 32),64; word_sub sp (word depth),depth]
                             [word pc,libmlkem_size; ea,el] /\
    nonoverlapping (pk,pklen) (word pc,libmlkem_size)
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+start) /\ read SP s = sp /\ read S1 s = ss /\
           read S2 s = pk /\ read S3 s = ct /\ read (memory :> bytes(ea,el)) s = ev /\
           read (memory :> bytes(pk,pklen)) s = num_of_bytelist ek /\
           read (memory :> bytes(word_add sp (word pklen),32)) s = num_of_bytelist m /\ read events s = e)
      (\s. read PC s = word(pc+finish) /\ read S2 s = word 0 /\
           read (memory :> bytes(ss,32)) s = num_of_bytelist(FST(mlkem_encaps_internal params ek m)) /\
           read (memory :> bytes(ct,ctlen)) s = num_of_bytelist(SND(mlkem_encaps_internal params ek m)) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f ct ss pk ek pc sp /\
             memaccess_inbounds e2
               [pk,pklen; ct,ctlen; ss,32; word_add sp (word pklen),64; word_add sp (word 32),64;
                word_sub sp (word depth),depth; word(pc+got_memset),4; word(pc+got_memcpy),4; ea,el;
                word(pc+rodata_mlk_KeccakF_RoundConstants),192; word(pc+rodata_mlk_zetas),256]
               [ct,ctlen; ss,32; word_add sp (word pklen),64; word_add sp (word 32),64; word_sub sp (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2] ,,
       MAYCHANGE [memory :> bytes(ct,ctlen); memory :> bytes(ss,32); memory :> bytes(word_add sp (word pklen),64);
                  memory :> bytes(word_add sp (word 32),64); memory :> bytes(word_sub sp (word depth),depth)])`);;

let enc_encrypt_trace at = at
 `\(ct:int32) (ss:int32) (pk:int32) (ek:byte list) pc (sp:int32).
   let v = word_add sp (word pklen) and b = word_add sp (word 32) in
   ITLIST APPEND
    [copy pc ss b (word 32:int32) (word(pc+finish):int32);
     [EventJump(word(pc+copycall):int32,word(pc+plt_memcpy),T);
      EventJump(word(pc+branch),word(pc+cont),F)];
     encrypt ct v pk (word_add sp (word 64)) (mlkem_slice packed 32 ek) pc sp (word(pc+indret):int32);
     [EventJump(word(pc+indcall),word(pc+indcpa),T)];
     g v b 64 pc (word_sub sp (word 544)) (word(pc+gret):int32);
     [EventJump(word(pc+gcall),word(pc+mlkem_sha3_512),T)];
     h pk (word_add sp (word hout)) pklen pc (word_sub sp (word 544)) (word(pc+hret):int32);
     [EventJump(word(pc+hcall),word(pc+mlkem_sha3_256),T)]] []`;;

let ENC_DERAND_ENCRYPT_RULE ?(kind=Dec_joint) ?sites k start ctlen depth params exec indcpa =
  let at = enc_encrypt_inst k start ctlen depth in
  let st i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let work = vsubst [mk_small_numeral depth,`d:num`] `word_add base (word d):int32` in
  let scratch = vsubst [work,`sp:int32`] o at in
  let ginput = `APPEND (m:byte list) (sha3_256 ek)` in
  let hash = mk_comb(`sha3_512`,ginput) in
  let lo = vsubst [hash,`h:byte list`] `mlkem_slice 0 32 h`
  and hi = vsubst [hash,`h:byte list`] `mlkem_slice 32 32 h` in
  let libs = [`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let choose name args th = FIRST_ASSUM (ENC_GATE_BIND name o MATCH_MP (SPECL args th)) in
  let nums = map WORD_REDUCE_CONV [`val(word 32:int32)`] in
  let deepen = WORD_RULE(vsubst [mk_small_numeral depth,`d:num`;mk_small_numeral(depth-544),`r:num`]
    `word_sub (word_add base (word d)) (word 544):int32 = word_add base (word r)`) in
  let call label i data =
    let subst = vsubst [st i,`s:riscvstate`] in
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st i) THEN
    USE_THEN label (MP_TAC o enc_gate_args (st i) (map subst data)) THEN
    CONV_TAC(LAND_CONV (REWRITE_CONV[LET_DEF;LET_END_DEF])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC (nums @ [LENGTH_MLKEM_SLICE; LENGTH_APPEND; LENGTH_SHA3_256; ALL;
       PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES; deepen; WORD_RULE `word_sub (word_add x y) y:int32 = x`]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC(nums @ [C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI; deepen;
       LENGTH_APPEND;LENGTH_MLKEM_SLICE;LENGTH_SHA3_256; ARITH_RULE `32+32=64`;
       WORD_RULE `word_sub (word_add x y) y:int32 = x`]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  let hash_call label i msg =
    call label i [`read A0 s`;`read A1 s`;msg;`pc:num`;`val(mc:int32)`;`mr:num`;`read SP s`;`read RA s`] in
  let stmt=enc_derand_observation kind sites (enc_encrypt_stmt at params) in
  prove(stmt,
    MAP_EVERY X_GEN_TAC libs THEN DISCH_THEN (fun th -> ASSUME_TAC th THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    choose "h" (hd libs::tl(tl libs)) (if kind=Dec_functional then MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT else MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL) THEN
    choose "g" (hd libs::tl(tl libs)) (if kind=Dec_functional then MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT else MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL) THEN
    choose "encrypt" libs indcpa THEN choose "copy" (tl libs) (match kind with
      Dec_functional->MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT | Dec_safety->MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE
      | Dec_joint->MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) THEN
    (if kind=Dec_functional then ALL_TAC else EXISTS_TAC (enc_encrypt_trace at) THEN X_GEN_TAC `e:(32 address_uarch_event)list`) THEN
    MAP_EVERY X_GEN_TAC [`ct:int32`;`ss:int32`;`pk:int32`;`ek:byte list`;`m:byte list`;`pc:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC depth THEN X_GEN_TAC `base:int32` THEN
    REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
       MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN (scratch `aligned 16 (sp:int32)`) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_256):int32` 5 THEN
    hash_call "h" 5 `ek:byte list` THEN
    SUBGOAL_THEN (scratch `read (memory :> bytes(word_add sp (word pklen),64)) s6 =
      num_of_bytelist(APPEND m (sha3_256 ek))`) ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `64 = 32+32`; READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; FIPS203_NUM_OF_BYTELIST_APPEND] THEN
      ASM_REWRITE_TAC[] THEN CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CHECKPK_NORMALIZE_TAC THEN RV32_IMAGE_STEPS_TAC exec (7--10) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_512):int32` 11 THEN
    hash_call "g" 11 ginput THEN
    MP_TAC(SPECL [scratch `word_add sp (word 32):int32`;st 12;hash] ENC_DERAND_KEY_HALVES) THEN
    CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[LENGTH_SHA3_512] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN CHECKPK_NORMALIZE_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (13--17) THEN RV32_JALR_STEP_TAC exec (at `word(pc+indcpa):int32`) 18 THEN
    call "encrypt" 18 ([`read A0 s`;`read A1 s`;`read A2 s`;`read A3 s`;`ek:byte list`] @
                       (if kind=Dec_safety then [] else [`m:byte list`;hi]) @ [`pc:num`;`mr:num`;`read SP s`;`read RA s`]) THEN
    RV32_IMAGE_STEPS_TAC exec (20--25) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` 26 THEN
    call "copy" 26 ([`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`] @
        (if kind=Dec_safety then [] else [mk_comb(`num_of_bytelist`,lo)]) @ [`read RA s`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[params;MLKEM_ENCAPS_PAIR;FST;SND] THEN REWRITE_TAC[GSYM params] THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
      ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL;deepen] THEN
      CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let ENC_DERAND_K2_ENCRYPT = assuming_proofs (fun () -> ENC_DERAND_ENCRYPT_RULE 2 0x99b4 768 11648 mlkem512
  ENC_DERAND_K2_EXEC MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let ENC_DERAND_K3_ENCRYPT = assuming_proofs (fun () -> ENC_DERAND_ENCRYPT_RULE 3 0xccfc 1088 16832 mlkem768
  ENC_DERAND_K3_EXEC MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let ENC_DERAND_K4_ENCRYPT = assuming_proofs (fun () -> ENC_DERAND_ENCRYPT_RULE 4 0x46f4 1568 22400 mlkem1024
  ENC_DERAND_K4_EXEC MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
