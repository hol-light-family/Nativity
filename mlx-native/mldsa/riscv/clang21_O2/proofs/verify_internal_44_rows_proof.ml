(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_rows_spec.ml";;

let MLDSA_VERIFY44_PACKED_ROW = prove
 (MLDSA_VERIFY44_PACKED_ROW_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(192*r+j) DIV 192 = r /\ (192*r+j) MOD 192 = j` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num`;
                    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `r:num`] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `j DIV 3 < 64` ASSUME_TAC THENL
     [MP_TAC(SPECL [`j:num`;`3`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[mld_polyvec_pack;mld_polyw1_pack_88;LET_DEF;LET_END_DEF;
        MLD_POLY_OF_POLYVEC;ARITH_RULE `q<64 ==> 4*q+0<256 /\ 4*q+1<256 /\
                                                 4*q+2<256 /\ 4*q+3<256`]]]);;

let MLDSA_VERIFY_INTERNAL_44_ROWS = prove
 (MLDSA_VERIFY_INTERNAL_44_ROWS_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let n = mk_small_numeral in
  let slot i = vsubst[n(0x5ca0+192*i),`off:num`] `word_add sp (word off):int32` in
  let name i = "row" ^ string_of_int i in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let ok i = vsubst[n i,`i:num`] `mld_unpack_hints_ret 80 4 (hb:num->byte) i = word 0` in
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
  let all_ok = `!i. i<4 ==> mld_unpack_hints_ret 80 4 (hb:num->byte) i = word 0` in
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
      MP_TAC(SPECL [`j:num`;`192`] DIVISION) THEN REWRITE_TAC[ARITH] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "decompose") ASSUME_TAC) THEN
      SUBGOAL_THEN `j DIV 192<4` MP_TAC THENL
       [USE_THEN "decompose" MP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `n<4 <=> n=0 \/ n=1 \/ n=2 \/ n=3`] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
      USE_THEN "decompose" (fun th -> GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [th]) THEN
      ASM_SIMP_TAC[MLDSA_VERIFY44_PACKED_ROW;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`mld_verify_w1 4 mld_poly_use_hint_88 rho zhat cphat key 80 hb`;
                    `j DIV 192`;`j MOD 192`] MLDSA_VERIFY44_PACKED_ROW) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]
     else ALL_TAC) in
  let rec split i =
    if i=4 then run true 4
    else ASM_CASES_TAC (ok i) THENL [split(i+1);run false (i+1)] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  let row = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] MLDSA_VERIFY_INTERNAL_44_ROW)
    (ASSUME `memset_full_contract mf ea el ev`) in
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`pc:num`;`sp:int32`;`pk:int32`;`sig:int32`;slot i;n i;`rho:num`;`key:num->byte`;
      `zhat:num->int32`;`cphat:num->int32`;`hb:num->byte`] row) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;ARITH] THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name i,`:(32 address_uarch_event)list`)) (LABEL_TAC(name i)))])
   (0--3) THEN split 0);;
