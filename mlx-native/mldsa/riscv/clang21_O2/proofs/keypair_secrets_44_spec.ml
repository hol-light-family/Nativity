(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_eta_4x_44_spec.ml";;

(* The caller draws s2 before s1, reusing the same four polynomial
   buffers. The trace depends on the eight acceptance lists. *)
let MLDSA44_KEYPAIR_SAMPLE_AND_PACK_SECRETS  = assuming_proofs (fun () ->
  let stmt=`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !sk pc sp (D:num->bool list).
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     nonoverlapping (word_sub sp (word 2272),6624) (sk,896) /\
     ALLPAIRS nonoverlapping [word_sub sp (word 2272),6624;sk,896] [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e rhoPrime rb.
     (!j. j<8 ==> mld_rej_eta_terminates 2 (mld_shake256_stream 66 (rhoPrime+2 EXP 512*val(word j:byte))) /\
       mld_poly_uniform_eta_declass 2 (mld_shake256_stream 66 (rhoPrime+2 EXP 512*val(word j:byte)))=D j) ==>
    ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
          read PC s=word(pc+0x997c) /\ read SP s=sp /\ read S1 s=sk /\
          read(memory :> bytes(word_add sp (word 4288),64)) s=rhoPrime /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+0x9a84) /\ read S3 s=word_add sk (word 512) /\ read S8 s=word_add sp (word 4288) /\
          read S11 s=word_add sp (word 32) /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(32+1024*j)),1024)) s=
              num_of_wordlist(list_of_seq(mld_poly_uniform_eta 2 rhoPrime (word j)) 256)) /\
          (!j. j<8 ==> !i. i<96 ==> read(memory :> bytes8(word_add sk (word((128+96*j)+i)))) s=
              mld_polyeta_pack_2 (mld_poly_uniform_eta 2 rhoPrime (word j)) i) /\
          read events s=APPEND delta e /\
          memaccess_inbounds delta [word_sub sp (word 2272),6624;word_add sk (word 128),768;
                                      word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                                   [word_sub sp (word 2272),6400;word_add sk (word 128),768])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5;S6;S7;S8;S11] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 2272),6400);memory :> bytes(word_add sk (word 128),768)])` in
  let exec=MLDSA_SIGNING_EXEC "keypair_44_sample_and_pack_secrets" (0x997c,0x9a84) in
  let pc=`pc:num` and n=mk_small_numeral in
  let addr k=vsubst[n k,`k:num`] `word_add base (word k):int32` and ip k=vsubst[n k,`k:num`] `word(pc+k):int32` in
  let top=addr 2272 and seed=addr 6560 and ds=`\j:num. word_add base (word(2304+1024*j)):int32` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES;LET_DEF;LET_END_DEF;
          WORD_RULE `word_sub (word_add base (word 2272)) (word 2272):int32=base`;
          WORD_RULE `word_sub (word_add base (word 2272)) (word 32):int32=word_add base (word 2240)`] in
  let lanes=DEPTH_CONV(fun t->if is_forall t && mem (rand(lhand(snd(dest_forall t)))) [`4`;`8`] then EXPAND_CASES_CONV t else failwith "not a lane") in
  let flat=lanes THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o CONV_RULE flat in
  let trace label th=X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let prep label th=MP_TAC(norm th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(trace label)] in
  let acceptance off=vsubst[n off,`off:num`] `\j:num. (D:num->bool list)(off+j)`
  and nonce off=vsubst[n off,`off:num`] `\j:num. word(off+j):byte` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let big label args j=let st=mk_var("s"^string_of_int(j-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    REMOVE_THEN label (MP_TAC o norm o SPECL((list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st])::args)) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let sample off label j=big label [`rhoPrime:num`;nonce off;`rb:int32`] j in
  let pack off label j=big label (imports@[vsubst[n off,`off:num`] `\j:num. mld_poly_uniform_eta 2 rhoPrime (word(off+j))`]) j in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "sampler" o MATCH_MP(SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_ETA_4X_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL)) THEN
    MAP_EVERY X_GEN_TAC [`sk:int32`;pc] THEN WORD_FORALL_OFFSET_TAC 2272 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`D:num->bool list`] THEN
    REWRITE_TAC(ar@[MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN CONV_TAC flat THEN
    REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    USE_THEN "sampler" (prep "s2" o SPECL[ds;seed;acceptance 4;pc;top;ip 0x99d4]) THEN
    USE_THEN "sampler" (prep "s1" o SPECL[ds;seed;acceptance 0;pc;top;ip 0x9a44]) THEN
    prep "pack2" (SPECL[top;pc;`sk:int32`] MLDSA44_KEYPAIR_PACK_S2) THEN prep "pack1" (SPECL[top;pc;`sk:int32`] MLDSA44_KEYPAIR_PACK_S1) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--21) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "mldsa44_poly_uniform_eta_4x")) 22 THEN
    RULE_ASSUM_TAC(norm) THEN sample 4 "s2" 23 THEN pack 4 "pack2" 24 THEN
    RV32_IMAGE_STEPS_TAC exec (25--35) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "mldsa44_poly_uniform_eta_4x")) 36 THEN
    RULE_ASSUM_TAC(norm) THEN sample 0 "s1" 37 THEN pack 0 "pack1" 38 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ar THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
