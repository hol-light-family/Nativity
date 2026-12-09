(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_spec.ml";;

let MLDSA_VERIFY_PACKED_ROW_32_STMT =
 `!f:num->num->int32. !r j. j<128 ==>
     mld_polyvec_pack 128 mld_polyw1_pack_32 (mld_polyvec f) (128*r+j) =
       mld_polyw1_pack_32 (f r) j`;;

let MLDSA_VERIFY_PACKED_ROW_32 = assume_spec MLDSA_VERIFY_PACKED_ROW_32_STMT;;

let mldsa_verify_internal_large_rows rows cols omega hintoff entry finish reject_pc
    row_code row_th =
  let n = mk_small_numeral in
  let coff = 0x820 + 1024*rows*cols in
  let zoff = coff+1024 in
  let packed = zoff+1024*cols+0xc0 in
  let at = vsubst [n rows,`rows:num`; n cols,`cols:num`; n omega,`omega:num`;
    n hintoff,`hintoff:num`; n (omega+rows),`hintlen:num`; n (32+320*rows),`pklen:num`;
    n coff,`coff:num`; n zoff,`zoff:num`; n packed,`rowslot:num`;
    n (256*rows*cols),`mcount:num`; n (256*cols),`zcount:num`;
    n (128*rows),`outlen:num`; n (packed+128*rows-32),`worklen:num`;
    n entry,`rowpc:num`; n finish,`finishpc:num`; n reject_pc,`rejectpc:num`] in
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    (find ((=) row_code o lhand o concl) (definitions())) (entry,finish) in
  let row_cases = ARITH_RULE (mk_iff (at `(r:num)<rows`,
    end_itlist (curry mk_disj) (List.init rows (fun i -> mk_eq(`r:num`,n i))))) in
  prove
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk sig rho key zhat cphat hb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [word_sub sp (word 48),48;word_add sp (word 32),worklen]
      [word pc,libmldsa_size;pk,pklen;word_add sig (word hintoff),hintlen;ea,el]
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr) /\
           read PC s = word(pc+rowpc) /\ read SP s = sp /\ read S2 s = pk /\ read S3 s = sig /\
           read S4 s = word 0 /\ read S5 s = word_add sp (word rowslot) /\ read S6 s = word rows /\
           (!i. i<mcount ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                           mld_polyvec_matrix_expand cols rho i) /\
           (!i. i<zcount ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = zhat i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word coff)) (word(4*i)))) s = cphat i) /\
           (!j. j<pklen ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!i. i<hintlen ==> read(memory :> bytes8(word_add sig (word(hintoff+i)))) s = hb i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = !i. i<rows ==> mld_unpack_hints_ret omega rows hb i = word 0 in
           read PC s = word(pc+(if good then finishpc else rejectpc)) /\
           (good ==> !j. j<outlen ==> read(memory :> bytes8(word_add sp (word(rowslot+j)))) s =
             mld_polyvec_pack 128 mld_polyw1_pack_32
               (mld_polyvec (mld_verify_w1 cols mld_poly_use_hint_32 rho zhat cphat key omega hb)) j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 48),48;word_add sp (word 32),worklen;
              pk,pklen;word_add sig (word hintoff),hintlen;ea,el;word(pc + got_memset),4;word(pc + rodata_mld_zetas),1024]
             [word_sub sp (word 48),48;word_add sp (word 32),2048;word_add sp (word rowslot),outlen])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
                  memory :> bytes(word_add sp (word 32),2048);
                  memory :> bytes(word_add sp (word rowslot),outlen)])`,
  let slot i = vsubst[n(packed+128*i),`off:num`] `word_add sp (word off):int32` in
  let name i = "row" ^ string_of_int i in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let ok i = vsubst[n i,`i:num`] (at `mld_unpack_hints_ret omega rows (hb:num->byte) i = word 0`) in
  let call i =
    SUBGOAL_THEN (vsubst[state i,`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr)`)
      ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REMOVE_THEN (name i) (fun th ->
      let events = list_mk_icomb "read" [`events`;state i] in
      FIRST_ASSUM(fun e ->
        if is_eq(concl e) && lhs(concl e) = events then
           MP_TAC(REWRITE_RULE[e] (SPECL [events;`mc:num`;`mr:num`] th))
        else failwith "incoming events")) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI;
        GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  let all_ok = at `!i. i<rows ==> mld_unpack_hints_ret omega rows (hb:num->byte) i = word 0` in
  let run good count =
    SUBGOAL_THEN (if good then all_ok else mk_neg all_ok) ASSUME_TAC THENL
     [CONV_TAC (ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC]) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    MAP_EVERY call (0--(count-1)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    (if good then
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`j:num`;`128`] DIVISION) THEN REWRITE_TAC[ARITH] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "decompose") ASSUME_TAC) THEN
      SUBGOAL_THEN (at `(j:num) DIV 128<rows`) MP_TAC THENL
       [USE_THEN "decompose" MP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      REWRITE_TAC[row_cases] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
      USE_THEN "decompose" (fun th -> GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [th]) THEN
      ASM_SIMP_TAC[MLDSA_VERIFY_PACKED_ROW_32;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [at `mld_verify_w1 cols mld_poly_use_hint_32 rho zhat cphat key omega hb`;
                    `j DIV 128`;`j MOD 128`] MLDSA_VERIFY_PACKED_ROW_32) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]
     else ALL_TAC) in
  let rec split i =
    if i=rows then run true rows
    else ASM_CASES_TAC (ok i) THENL [split(i+1);run false (i+1)] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  let row = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] row_th)
    (ASSUME `memset_full_contract mf ea el ev`) in
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`pc:num`;`sp:int32`;`pk:int32`;`sig:int32`;slot i;n i;`rho:num`;`key:num->byte`;
      `zhat:num->int32`;`cphat:num->int32`;`hb:num->byte`] row) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name i,`:(32 address_uarch_event)list`)) (LABEL_TAC(name i)))])
   (0--(rows-1)) THEN split 0);;

let MLDSA_VERIFY_INTERNAL_65_ROWS  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_rows 6 5 55 3248 0xf720 0xf800 0xf948
    `rv32im_mldsa_multilevel_O2_verify_internal_row_65_mc:byte list` MLDSA_VERIFY_INTERNAL_65_ROW);;

let MLDSA_VERIFY_INTERNAL_87_ROWS  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_rows 8 7 75 4544 0x1402c 0x1410c 0x14254
    `rv32im_mldsa_multilevel_O2_verify_internal_row_87_mc:byte list` MLDSA_VERIFY_INTERNAL_87_ROW);;
