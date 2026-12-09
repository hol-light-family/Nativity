(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

(* The shared proof tactics use the ABI name from the flag-bearing backends. *)
let MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI = MAYCHANGE_REGS_PERMITTED_BY_ABI;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_dot_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_arithmetic_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_decode_hints_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_pack_row_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let mldsa_verify_internal_large_row level rows cols omega hint_base
    challenge_off zoff entry finish reject_pc row_dot row_arithmetic decode_hints pack_row =
  let exec = MLDSA_SIGNING_EXEC ("verify_internal_row_" ^ string_of_int level) (entry,finish) in
  let n = mk_small_numeral in
  let at = vsubst [n rows,`rows:num`; n cols,`cols:num`; n omega,`omega:num`;
    n (32+320*rows),`keybytes:num`; n hint_base,`hintbase:num`; n (omega+rows),`hintlen:num`;
    n (256*rows*cols),`matrixwords:num`; n (256*cols),`zwords:num`;
    n challenge_off,`challengeoff:num`; n zoff,`zoff:num`;
    n (zoff + 1024*cols - 32),`worklen:num`;
    n entry,`rowpc:num`; n finish,`finishpc:num`; n reject_pc,`rejectpc:num`] in
  let good = at `mld_unpack_hints_ret omega rows (hb:num->byte) row = word 0` in
  let row_cases = ARITH_RULE (mk_imp (at `(row:num)<rows`,
    end_itlist (curry mk_disj)
      (List.init rows (fun i -> mk_eq(`row:num`,n i))))) in
  let each_row tac =
    MP_TAC row_cases THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN tac in
  prove
 (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp pk sig d row rho key zhat cphat hb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\ row<rows /\
    ALLPAIRS nonoverlapping [word_sub sp (word 48),48;word_add sp (word 32),2048;d,128]
      [word pc,libmldsa_size;pk,keybytes;word_add sig (word hintbase),hintlen;ea,el] /\
    nonoverlapping (d,128) (word_add sp (word 32),2048)
    ==> ?delta. !e mc mr.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr) /\
           read PC s = word(pc+rowpc) /\ read SP s = sp /\ read S2 s = pk /\ read S3 s = sig /\
           read S4 s = word row /\ read S5 s = d /\ read S6 s = word rows /\
           (!i. i<matrixwords ==> read(memory :> bytes32(word_add (word_add sp (word 0x820)) (word(4*i)))) s =
                           mld_polyvec_matrix_expand cols rho i) /\
           (!i. i<zwords ==> read(memory :> bytes32(word_add (word_add sp (word zoff)) (word(4*i)))) s = zhat i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add (word_add sp (word challengeoff)) (word(4*i)))) s = cphat i) /\
           (!j. j<keybytes ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!i. i<hintlen ==> read(memory :> bytes8(word_add sig (word(hintbase+i)))) s = hb i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = mld_unpack_hints_ret omega rows hb row = word 0 in
           read PC s = word(pc+(if good then if (row:num)+1=rows then finishpc else rowpc else rejectpc)) /\
           (good ==> read S4 s = word(row+1) /\ read S5 s = word_add d (word 128) /\
             (!i. i<128 ==> read(memory :> bytes8(word_add d (word i))) s =
                  mld_polyw1_pack_32
                    (mld_verify_w1 cols mld_poly_use_hint_32 rho zhat cphat key omega hb row) i)) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 48),48;word_add sp (word 32),worklen;d,128;
              pk,keybytes;word_add sig (word hintbase),hintlen;ea,el;word(pc + got_memset),4;word(pc + rodata_mld_zetas),1024]
             [word_sub sp (word 48),48;word_add sp (word 32),2048;d,128])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);
                  memory :> bytes(word_add sp (word 32),2048);memory :> bytes(d,128)])`,
  let matrix = at `mld_polyvec_matrix_expand cols rho` in
  let dot = at `mld_polyvec_pointwise_acc_montgomery cols
    (\j. mld_polyvec_matrix_expand cols rho ((256*cols)*row+j)) zhat` in
  let stack16 = WORD_RULE
    `word_sub sp (word 16):int32 = word_add (word_sub sp (word 48)) (word 32)` in
  let stack32 = WORD_RULE
    `word_sub sp (word 32):int32 = word_add (word_sub sp (word 48)) (word 16)` in
  let x = subst [dot,`row_dot:num->int32`]
    `mld_poly_caddq (mld_poly_invntt_tomont (mld_poly_reduce
       (mld_poly_sub row_dot
          (mld_poly_pointwise_montgomery
            (mld_poly_ntt (mld_poly_shiftl (mld_polyt1_unpack (\j. key(32+320*row+j))))) cphat))))` in
  let y = at `mld_unpack_hints omega hb row` in
  let choose n th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN ((NONOVERLAPPING_TAC THEN NO_TAC) ORELSE each_row NONOVERLAPPING_TAC);
      DISCH_THEN(X_CHOOSE_THEN (mk_var(n,`:(32 address_uarch_event)list`)) (LABEL_TAC n))] in
  let apply name state args next =
    SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc (val(mf:int32)) mr)`)
      ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[] ;ALL_TAC] THEN
    REMOVE_THEN name (fun call ->
      let events = list_mk_icomb "read" [`events`;state] in
      FIRST_ASSUM (fun th -> if is_eq(concl th) && lhs(concl th)=events then
        MP_TAC(REWRITE_RULE[th] (SPECL (events::args) call)) else failwith "entering events")) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI;
      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    RISCV_BIGSTEP_TAC exec next THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC]) THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
      then ALL_TAC else ASM_SIMP_TAC[ARITH_RULE (at `(row:num)<rows /\ j<320 ==> (32+320*row)+j<keybytes`);
        GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC;
        mld_polyvec_matrix_pointwise_montgomery;MLD_POLYVEC_COEFF]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  let layout th = SPECL [`pc:num`;`sp:int32`] th in
  choose "dot" (SPEC `row:num` (layout row_dot)) THEN
  choose "arithmetic" (SPECL [`pk:int32`;`row:num`] (layout row_arithmetic)) THEN
  let decode = MATCH_MP (SPECL [`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
    decode_hints) (ASSUME `memset_full_contract mf ea el ev`) in
  choose "hints" (SPECL [`sig:int32`;`row:num`;`hb:num->byte`] (layout decode)) THEN
  choose "pack" (SPECL [`d:int32`;x;y;`row:num`] (layout pack_row)) THEN
  ASM_CASES_TAC good THEN
  (META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC]) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  let imports = [`mc:num`;`val(mf:int32)`;`mr:num`] in
  apply "dot" `s0:riscvstate` ([matrix;`zhat:num->int32`] @ imports) "s1" THEN
  apply "arithmetic" `s1:riscvstate` ([`key:num->byte`;dot;`cphat:num->int32`] @ imports) "s2" THEN
  apply "hints" `s2:riscvstate` [`mc:num`;`mr:num`] "s3" THEN
  W(fun (asl,_) ->
    if exists(fun (_,th) -> concl th = good) asl
    then apply "pack" `s3:riscvstate` imports "s4" else ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[stack16;stack32]) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[mld_verify_w1;mld_polyvec_matrix_pointwise_montgomery;
    GSYM APPEND_ASSOC;APPEND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
  W(fun (_,g) -> if fst(strip_comb g) =
    `memaccess_inbounds:(32 address_uarch_event)list->(int32#num)list->(int32#num)list->bool`
    then (DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE each_row DISCHARGE_MEMACCESS_INBOUNDS_TAC
    else ALL_TAC) THEN
  ASM_SIMP_TAC[mld_verify_w1;ADD_ASSOC]));;

let MLDSA_VERIFY_INTERNAL_65_ROW  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_row 65 6 5 55 3248 0x8020 0x8420 0xf720 0xf800 0xf948
    MLDSA_VERIFY_INTERNAL_65_ROW_DOT MLDSA_VERIFY_INTERNAL_65_ROW_ARITHMETIC
    MLDSA_VERIFY_INTERNAL_65_DECODE_HINTS MLDSA_VERIFY_INTERNAL_65_PACK_ROW);;

let MLDSA_VERIFY_INTERNAL_87_ROW  = assuming_proofs (fun () ->
  mldsa_verify_internal_large_row 87 8 7 75 4544 0xe820 0xec20 0x1402c 0x1410c 0x14254
    MLDSA_VERIFY_INTERNAL_87_ROW_DOT MLDSA_VERIFY_INTERNAL_87_ROW_ARITHMETIC
    MLDSA_VERIFY_INTERNAL_87_DECODE_HINTS MLDSA_VERIFY_INTERNAL_87_PACK_ROW);;
