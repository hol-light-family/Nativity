(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_2_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Both groups use the same four 1024-byte sampler outputs. The first
   writes the s2 encoding at sk+512. The second writes s1 at sk+128. *)
let mldsa44_keypair_pack_s first entry =
  let off=if first then 512 else 128 and num=mk_small_numeral in
  let saved=if first then `read S3 s=word_add sk (word 512)` else `read S7 s=word_add sk (word 128)` in
  let bind=vsubst[num off,`off:num`;num entry,`entry:num`;num(entry+64),`exit:num`;
    list_mk_abs([`sk:int32`;`s:riscvstate`],saved),`live:int32->riscvstate->bool`] in
  let stmt=bind `!sp pc sk. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_sub sp (word 32),4160) (sk,896) /\
    ALL (nonoverlapping (word pc,libmldsa_size)) [word_sub sp (word 32),4160;sk,896] ==>
    ?delta. !e mc ms rb (X:num->num->int32). ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sk /\ live sk s /\
          read S6 s=word_add sp (word 1056) /\ read S5 s=word_add sp (word 2080) /\ read S4 s=word_add sp (word 3104) /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(32+1024*j)),1024)) s=num_of_wordlist(list_of_seq (X j) 256)) /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\
          (!j. j<4 ==> !i. i<96 ==> read(memory :> bytes8(word_add (word_add sk (word(off+96*j))) (word i))) s=mld_polyeta_pack_2 (X j) i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 32),4160;word_add sk (word off),384]
            [word_sub sp (word 32),32;word_add sk (word off),384])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 32),32);memory :> bytes(word_add sk (word off),384)])` in
  let exec=MLDSA_SIGNING_EXEC ("keypair_pack_s_44_"^string_of_int entry)(entry,entry+64) in
  let js=0--3 and addr p k=vsubst[p,`p:int32`;num k,`k:num`] `word_add p (word k):int32` in
  let buf j=addr `base:int32` (64+1024*j) and dst j=addr `sk:int32` (off+96*j) in
  let poly j=mk_comb(`X:num->num->int32`,num j) in
  let top=addr `base:int32` 32 and stack=WORD_RULE `word_sub (word_add base (word 32)) (word 32):int32=base` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;stack] in
  let lanes=DEPTH_CONV(fun t->if is_forall t && rand(lhand(snd(dest_forall t)))=`4` then EXPAND_CASES_CONV t else failwith "lane") in
  let flat=lanes THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let call j=let k=1+5*j in RV32_IMAGE_STEPS_TAC exec(k--(k+2)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyeta_pack):int32` (k+3) THEN
    MLDSA_SPONGE_CALL_TAC ~simps:ar exec "pack" [`read events s`;dst j;buf j;poly j;`pc:num`;top;`read RA s`;`mc:num`;`ms:num`;`rb:num`] (k+4) in
  let callee=MLDSA_NATIVE_POLYETA_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  prove(stmt,X_CHOOSE_THEN(mk_var("pack",type_of(fst(dest_exists(concl callee))))) (LABEL_TAC "pack")callee THEN
    WORD_FORALL_OFFSET_TAC 32 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[stack;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC flat THEN
    REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    MAP_EVERY(fun j->SUBGOAL_THEN(vsubst[buf j,`p:int32`;poly j,`x:num->int32`]
      `!i. i<256 ==> read(memory :> bytes32(word_add p (word(4*i)))) s0=x i`)
      (fun th->ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE ar th)) THENL
      [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MLDSA_RV32_READ_POLY_COEFF THEN ASM_REWRITE_TAC[ETA_AX];ALL_TAC])js THEN
    MAP_EVERY call js THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA44_KEYPAIR_PACK_S2 = assuming_proofs (fun () ->
  mldsa44_keypair_pack_s true 0x99d4);;

let MLDSA44_KEYPAIR_PACK_S1 = assuming_proofs (fun () ->
  mldsa44_keypair_pack_s false 0x9a44);;
