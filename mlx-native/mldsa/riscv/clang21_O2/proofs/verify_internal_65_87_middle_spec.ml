(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_to_rows_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_rows_spec.ml";;

let mldsa_verify_internal_large_middle rows cols omega tau seedbytes entry finish reject_pc
    to_rows row_loop =
  let zoff = 0x820 + 1024*(rows*cols+1) in
  let work_end = zoff + 1024*cols in
  let packed = work_end + 0xc0 in
  let at = vsubst (List.map (fun (x,t) -> mk_small_numeral x,t)
    [rows,`rowcount:num`; cols,`cols:num`; omega,`omega:num`; tau,`tau:num`;
     seedbytes,`seedbytes:num`; seedbytes+640*cols,`hintoff:num`; omega+rows,`hintlen:num`;
     32+320*rows,`pklen:num`; 256*cols,`zcount:num`; zoff,`zoff:num`;
     work_end+0x40,`seedoff:num`; packed,`packedoff:num`; 128*rows,`packedlen:num`;
     work_end-32,`worklen:num`; packed+128*rows-32,`readlen:num`;
     entry,`entry:num`; finish,`finish:num`; reject_pc,`rejectpc:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_internal_middle_" ^ string_of_int rows) (entry,finish) in
  prove
 (at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp pk sig rho key z challenge hb (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates rowcount cols rho /\ mld_poly_challenge_terminates tau seedbytes challenge /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 32),readlen]
        [word pc,libmldsa_size;pk,pklen;word_add sig (word hintoff),hintlen;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read S2 s = pk /\ read S3 s = sig /\
           (!i. i<zcount ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = z i) /\
           read(memory :> bytes(pk,32)) s = rho /\
           read(memory :> bytes(word_add sp (word seedoff),seedbytes)) s = challenge /\
           (!j. j<pklen ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!j. j<hintlen ==> read(memory :> bytes8(word_add sig (word(hintoff+j)))) s = hb j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = !i. i<rowcount ==> mld_unpack_hints_ret omega rowcount hb i = word 0 in
           let rows = mld_polyvec_pack 128 mld_polyw1_pack_32
              (mld_polyvec (mld_verify_w1 cols mld_poly_use_hint_32 rho
                (mld_polyvec_map mld_poly_ntt z) (mld_poly_ntt (mld_poly_challenge tau seedbytes challenge)) key omega hb)) in
           read PC s = word(pc+(if good then finish else rejectpc)) /\
           (good ==> !j. j<packedlen ==> read(memory :> bytes8(word_add sp (word(packedoff+j)))) s = rows j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
            [word_sub sp (word 5072),5072;word_add sp (word 32),readlen;pk,pklen;word_add sig (word hintoff),hintlen;
             ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
            [word_sub sp (word 5072),5072;word_add sp (word 32),worklen;word_add sp (word packedoff),packedlen])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);
                  memory :> bytes(word_add sp (word 32),worklen);
                  memory :> bytes(word_add sp (word packedoff),packedlen)])`,
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let layout label th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let apply label events args next =
    REMOVE_THEN label (fun call -> FIRST_ASSUM(fun old ->
      if is_eq(concl old) && lhs(concl old) = events then
        MP_TAC(REWRITE_RULE[old] (SPECL (events::args) call))
      else failwith "entering events")) THEN
    ASM_REWRITE_TAC(LET_DEF::LET_END_DEF::MAYCHANGE_REGS_PERMITTED_BY_ABI::norm) THEN
    RISCV_BIGSTEP_TAC exec next THEN RULE_ASSUM_TAC(REWRITE_RULE norm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  let mf_args = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
  and common = [`pc:num`;`sp:int32`;`pk:int32`;`sig:int32`;`rho:num`] in
  let copy = ASSUME `memcpy_full_contract mc ea el ev`
  and fill = ASSUME `memset_full_contract mf ea el ev` in
  layout "prepare" (SPECL (common @ [`challenge:num`;`mr:int32`])
    (MATCH_MP (SPECL (`mc:int32`::mf_args) to_rows) (CONJ copy fill))) THEN
  layout "rows" (SPECL (common @ [`key:num->byte`;`mld_polyvec_map mld_poly_ntt z`;
    at `mld_poly_ntt (mld_poly_challenge tau seedbytes challenge)`;`hb:num->byte`])
    (MATCH_MP (SPECL mf_args row_loop) fill)) THEN
  EXISTS_TAC `APPEND (rows:(32 address_uarch_event)list) prepare` THEN GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  apply "prepare" `read events s0:(32 address_uarch_event)list`
    [`z:num->int32`;`key:num->byte`;`hb:num->byte`] "s1" THEN
  apply "rows" `read events s1:(32 address_uarch_event)list`
    [`val(mc:int32)`;`val(mr:int32)`] "s2" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
    `word_sub sp (word 48):int32 = word_add (word_sub sp (word 5072)) (word 5024)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(APPEND::GSYM APPEND_ASSOC::norm) THEN
  REPEAT CONJ_TAC THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
  MONOTONE_MAYCHANGE_TAC);;

let MLDSA_VERIFY_INTERNAL_65_MIDDLE  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_middle 6 5 55 49 48 0xf6b0 0xf800 0xf948
    MLDSA_VERIFY_INTERNAL_65_TO_ROWS MLDSA_VERIFY_INTERNAL_65_ROWS);;

let MLDSA_VERIFY_INTERNAL_87_MIDDLE  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_middle 8 7 75 60 64 0x13fbc 0x1410c 0x14254
    MLDSA_VERIFY_INTERNAL_87_TO_ROWS MLDSA_VERIFY_INTERNAL_87_ROWS);;
