(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_spec.ml";;

let MLDSA_SIGNING_ABSORB_EMPTY_STMT =
 `!S pos. pos < 136 ==> mld_keccak_absorb 136 S pos 0 0 = (S,pos)`;;

let MLDSA_SIGNING_ABSORB_EMPTY = assume_spec MLDSA_SIGNING_ABSORB_EMPTY_STMT;;

let rv32_mldsa_sign_hash_absorb_events = new_definition
 `rv32_mldsa_sign_hash_absorb_events off skip f (sp:int32) (src:int32) (pos:num) len pc =
    let ip = \n. word(pc+n):int32 in
    if len = 0 then [EventJump(ip off,ip(off+24),T)]
    else APPEND (f (word_add sp (word skip)) src pos len pc sp (ip(off+24)))
      [EventJump(ip(off+20),ip mldsa_shake256_absorb,T);EventJump(ip off,ip(off+4),F)]`;;

(* Both optional inputs of mld_H are skipped at zero length. Expose a
   single absorb state update across the branch and the call so that
   the surrounding hash proof can join before finalize. *)
let mldsa_signing_hash_absorb off skip lenreg srcreg =
  let num = mk_small_numeral in
  let at = vsubst[num off,`off:num`;num (off+24),`next:num`;num skip,`skip:num`;
       lenreg,`nreg:(riscvstate,int32)component`;srcreg,`areg:(riscvstate,int32)component`] in
  let exec = MLDSA_SIGNING_EXEC ("sign_hash_absorb_" ^ string_of_int off) (off,off+24) in
  let ctx = at `word_add sp (word skip):int32` in
  let stmt = at `?trace. !e src len (S:1600 word) pos M pc cp ms rb sp.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ len < 2 EXP 32 /\ pos < 136 /\
    ALLPAIRS nonoverlapping [word_add sp (word skip),204;word_sub sp (word 320),320]
                            [src,len;word pc,libmldsa_size]
    ==> ensures riscv
     (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc+off) /\ read SP s = sp /\
          read (areg:(riscvstate,int32)component) s = src /\ read (nreg:(riscvstate,int32)component) s = word len /\
          read(memory :> wbytes(word_add sp (word skip))) s = S /\
          read(memory :> bytes32(word_add (word_add sp (word skip)) (word 200))) s = word pos /\
          read(memory :> bytes(src,len)) s = M /\ read events s = e)
     (\s. read PC s = word(pc+next) /\
          read(memory :> wbytes(word_add sp (word skip))) s = FST(mld_keccak_absorb 136 S pos len M) /\
          read(memory :> bytes32(word_add (word_add sp (word skip)) (word 200))) s = word(SND(mld_keccak_absorb 136 S pos len M)) /\
          (?d. read events s = APPEND d e /\ d = trace sp src pos len pc /\
               memaccess_inbounds d [word_add sp (word skip),204;src,len;word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                    [word_add sp (word skip),204;word_sub sp (word 320),320]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(word_add sp (word skip),204);memory :> bytes(word_sub sp (word 320),320)])` in
  prove(stmt,
    let abs = MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
    let f = mk_var("fa",type_of(fst(dest_exists(concl abs)))) in
    X_CHOOSE_THEN f (LABEL_TAC "absorb") abs THEN
    EXISTS_TAC(list_mk_icomb "rv32_mldsa_sign_hash_absorb_events" [num off;num skip;f]) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD_0;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC [] THEN
    SUBGOAL_THEN `val(word len:int32) = len` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD;MOD_LT;DIMINDEX_32];ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(`aligned 4:int32->bool`,ctx)) ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `pos <= 136` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `len = 0` THENL
     [SUBGOAL_THEN `M = 0` ASSUME_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o SYM o REWRITE_RULE[ASSUME `len = 0`;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] o
                   check (fun h -> is_eq(concl h) && rand(concl h) = `M:num`));ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec [1] THEN MLDSA_SIGNING_BRANCH_TAC;
      SUBGOAL_THEN `~(word len:int32 = word 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec [1] THEN MLDSA_SIGNING_BRANCH_TAC THEN
      RV32_IMAGE_STEPS_TAC exec (2--5) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256_absorb):int32` 6 THEN
      MLDSA_SPONGE_CALL_TAC ~simps:[WORD_ADD_0;ARITH_RULE `p < 136 ==> p <= 136`] exec "absorb"
       [`read events s`;ctx;`src:int32`;`S:1600 word`;`pos:num`;`len:num`;`M:num`;`pc:num`;
        `cp:num`;`ms:num`;`rb:num`;`sp:int32`;`read RA s`] 7] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[MLDSA_SIGNING_ABSORB_EMPTY;FST;SND;WORD_ADD_0;
      rv32_mldsa_sign_hash_absorb_events;LET_DEF;LET_END_DEF;MESON[]
        `(?d. P d /\ d = a /\ Q d) <=> P a /\ Q a`;APPEND;GSYM APPEND_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SIGNING_H44_ABSORB2  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0xabbc 8 `S4` `S5`);;

let MLDSA_SIGNING_H44_ABSORB3  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0xabd4 8 `S2` `S3`);;
