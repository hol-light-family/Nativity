(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_transform_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_matrix_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_challenge_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_ntt_spec.ml";;

let mldsa_verify_internal_to_rows rows cols tau seedbytes entry finish
    (z_ntt,matrix,challenge,challenge_ntt,row_init) =
  let mat = 0x820 in
  let coff = mat + rows*cols*1024 in
  let zoff = coff + 1024 in
  let work_end = zoff + cols*1024 in
  let at = vsubst (List.map (fun (n,v) -> mk_small_numeral n,v)
    [rows,`rows:num`;cols,`cols:num`;tau,`tau:num`;seedbytes,`seedbytes:num`;
     entry,`entry:num`;finish,`finish:num`;coff,`coff:num`;zoff,`zoff:num`;
     work_end-mat,`workbytes:num`;work_end+0x40,`seedoff:num`;work_end+0xc0,`packed:num`;
     cols*256,`zcount:num`;rows*cols*256,`mcount:num`;
     cols*1024,`zbytes:num`;rows*cols*1024,`mbytes:num`;32+320*rows,`pkbytes:num`;
     seedbytes+640*cols,`hintoff:num`; (if rows=6 then 61 else 83),`hintbytes:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_to_rows_" ^ string_of_int rows) (entry,finish) in
  prove
 (at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp pk sig rho challenge (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates rows cols rho /\ mld_poly_challenge_terminates tau seedbytes challenge /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 0x820),workbytes]
      [word pc,libmldsa_size;pk,pkbytes;word_add sig (word hintoff),hintbytes;ea,el]
    ==> ?delta. !e z key hb.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read S2 s = pk /\ read S3 s = sig /\
           (!i. i<zcount ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = z i) /\
           read(memory :> bytes(pk,32)) s = rho /\
           read(memory :> bytes(word_add sp (word seedoff),seedbytes)) s = challenge /\
           (!j. j<pkbytes ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!j. j<hintbytes ==> read(memory :> bytes8(word_add sig (word(hintoff+j)))) s = hb j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+finish) /\ read SP s = sp /\ read S2 s = pk /\ read S3 s = sig /\
           read S4 s = word 0 /\ read S5 s = word_add sp (word packed) /\ read S6 s = word rows /\
           (!i. i<mcount ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                             mld_polyvec_matrix_expand cols rho i) /\
           (!i. i<zcount ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s =
                             mld_polyvec_map mld_poly_ntt z i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word coff)) (word(4*i)))) s =
                          mld_poly_ntt (mld_poly_challenge tau seedbytes challenge) i) /\
           (!j. j<pkbytes ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!j. j<hintbytes ==> read(memory :> bytes8(word_add sig (word(hintoff+j)))) s = hb j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 5072),5072;word_add sp (word 0x820),mbytes;
              word_add sp (word coff),1024;word_add sp (word zoff),zbytes;
              pk,32;word_add sp (word seedoff),seedbytes;ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;
              word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub sp (word 5072),5072;word_add sp (word 0x820),mbytes;
              word_add sp (word coff),1024;word_add sp (word zoff),zbytes])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);
                  memory :> bytes(word_add sp (word 0x820),mbytes);
                  memory :> bytes(word_add sp (word coff),1024);
                  memory :> bytes(word_add sp (word zoff),zbytes)])`,
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let layout name th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
  let exec_call name args i =
    SUBGOAL_THEN (vsubst[state(i-1),`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b)
         (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
      ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REMOVE_THEN name (fun call -> FIRST_ASSUM(fun old ->
      let events = list_mk_icomb "read" [`events`;state(i-1)] in
      if is_eq(concl old) && lhs(concl old) = events
      then MP_TAC(REWRITE_RULE[old] (SPECL (events::args) call))
      else failwith "entering events")) THEN
    ASM_REWRITE_TAC(LET_DEF::LET_END_DEF::MAYCHANGE_REGS_PERMITTED_BY_ABI::norm) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int i) THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  layout "zntt" (SPECL [`sp:int32`;`pc:num`] z_ntt) THEN
  let mc_mf = [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
  and mf = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let fill = ASSUME `memset_full_contract mf ea el ev`
  and copy = ASSUME `memcpy_full_contract mc ea el ev` in
  let header = [`pc:num`;`sp:int32`] in
  layout "matrix" (SPECL (header @ [`pk:int32`;`rho:num`])
    (MATCH_MP (SPECL mc_mf matrix) (CONJ copy fill))) THEN
  layout "challenge" (SPECL (header @ [`challenge:num`;`mc:int32`;`mr:int32`])
    (MATCH_MP (SPECL mf challenge) fill)) THEN
  layout "cntt" (SPECL [`sp:int32`;`pc:num`] challenge_ntt) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN
  ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  exec_call "zntt" (`z:num->int32`::imports) 1 THEN
  exec_call "matrix" [`mr:int32`] 2 THEN
  exec_call "challenge" [] 3 THEN
  exec_call "cntt" (at `mld_poly_challenge tau seedbytes challenge`::imports) 4 THEN
  MP_TAC(SPECL [`pc:num`;`sp:int32`;`read events s4`] row_init) THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s5" THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  RULE_ASSUM_TAC(REWRITE_RULE(map (fun n -> WORD_RULE (vsubst
      [mk_small_numeral n,`n:num`;mk_small_numeral(5072-n),`m:num`]
      `word_sub sp (word n):int32 = word_add (word_sub sp (word 5072)) (word m)`))
    [48;64;752])) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC(APPEND::GSYM APPEND_ASSOC::norm) THEN
  REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC));;

let MLDSA_VERIFY_INTERNAL_65_TO_ROWS  = assuming_proofs (fun () ->
  mldsa_verify_internal_to_rows 6 5 49 48 0xf6b0 0xf720
    (MLDSA_VERIFY_INTERNAL_65_Z_NTT,MLDSA_VERIFY_INTERNAL_65_MATRIX,
     MLDSA_VERIFY_INTERNAL_65_CHALLENGE,MLDSA_VERIFY_INTERNAL_65_CHALLENGE_NTT,
     MLDSA_VERIFY_INTERNAL_65_ROW_INIT));;

let MLDSA_VERIFY_INTERNAL_87_TO_ROWS  = assuming_proofs (fun () ->
  mldsa_verify_internal_to_rows 8 7 60 64 0x13fbc 0x1402c
    (MLDSA_VERIFY_INTERNAL_87_Z_NTT,MLDSA_VERIFY_INTERNAL_87_MATRIX,
     MLDSA_VERIFY_INTERNAL_87_CHALLENGE,MLDSA_VERIFY_INTERNAL_87_CHALLENGE_NTT,
     MLDSA_VERIFY_INTERNAL_87_ROW_INIT));;
