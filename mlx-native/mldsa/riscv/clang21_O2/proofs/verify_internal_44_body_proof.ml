(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_body_spec.ml";;

let MLDSA_VERIFY44_RESULT = prove
 (MLDSA_VERIFY44_RESULT_STMT,
  REWRITE_TAC[mldsa_verify44_ok;mld_verify_internal_ok;LET_DEF;LET_END_DEF;ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let MLDSA_VERIFY_INTERNAL_44_BODY = prove
 (MLDSA_VERIFY_INTERNAL_44_BODY_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let model = REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_VERIFY44_RESULT in
  let mt = [`mc:int32`;`mf:int32`;`ea:int32`;`el:num`;`ev:num`]
  and ft = [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let fill = ASSUME `memset_full_contract mf ea el ev`
  and copy = ASSUME `memcpy_full_contract mc ea el ev` in
  let pcsp = [`pc:num`;`sp:int32`]
  and cp = `val(mc:int32)` and ms = `val(mf:int32)` and rb = `val(mr:int32)` in
  let zk = `\j. (sg:num->byte)(32+j)` and hb = `\j. (sg:num->byte)(2336+j)` in
  let z = `mld_polyvec_unpack 576 mld_polyz_unpack_17 (\j. (sg:num->byte)(32+j))` in
  let rho = `num_of_bytelist(list_of_seq (key:num->byte) 32)` and c = `num_of_bytelist(list_of_seq (sg:num->byte) 32)` in
  let pk = `list_of_seq (key:num->byte) 1312` in
  let rows = `mld_polyvec_pack 192 mld_polyw1_pack_88
    (mld_polyvec (mld_verify_w1 4 mld_poly_use_hint_88 (num_of_bytelist(list_of_seq key 32))
       (mld_polyvec_map mld_poly_ntt (mld_polyvec_unpack 576 mld_polyz_unpack_17 (\j. sg(32+j))))
       (mld_poly_ntt (mld_poly_challenge 39 32 (num_of_bytelist(list_of_seq sg 32)))) key 80 (\j. sg(2336+j))))` in
  let regs = map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--11) in
  let znorm = `mld_polyvec_chknorm 4 (mld_polyvec_unpack 576 mld_polyz_unpack_17 (\j. sg(32+j))) (word 130994)=word 0` in
  let good = `!i. i<4 ==> mld_unpack_hints_ret 80 4 (\j. sg(2336+j)) i=word 0` in
  let normal = `(ext:int32)=word 0` in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC] in
  let pick name th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
      REPEAT CONJ_TAC THEN ((ASM_ARITH_TAC THEN NO_TAC) ORELSE (NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
       W(fun (_,g) -> print_term g;failwith name));
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
  let apply image name args i =
    (if image then
      SUBGOAL_THEN (vsubst[state(i-1),`s:riscvstate`]
        `ALL (\(a,b). bytes_loaded s a b)
           (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
        ASSUME_TAC THENL
         [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC]
     else ALL_TAC) THEN
    REMOVE_THEN name (fun call -> FIRST_ASSUM(fun old ->
      let events = list_mk_icomb "read" [`events`;state(i-1)] in
      if is_eq(concl old) && lhs(concl old) = events
      then MP_TAC(REWRITE_RULE[old] (SPECL (events::args) call))
      else failwith "entering events")) THEN
    ASM_REWRITE_TAC(C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::LENGTH_LIST_OF_SEQ::LET_DEF::LET_END_DEF::norm) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int i) THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    W(fun (_,g) -> if fst(strip_comb g) = `eventually:(riscvstate->riscvstate->bool)->(riscvstate->bool)->riscvstate->bool`
       then ALL_TAC else ASM_SIMP_TAC(ARITH_RULE `j<2304 ==> 32+j<2420`::
       ARITH_RULE `i<84 ==> 2336+i<2420`::norm) THEN W(fun (_,g) -> print_term g;ALL_TAC)) in
  let establish_memory i addr size bytes =
    SUBGOAL_THEN (vsubst[state i,`s:riscvstate`;addr,`a:int32`;size,`n:num`;bytes,`f:num->byte`]
       `read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq f n)`) ASSUME_TAC THENL
     [REWRITE_TAC(MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8::norm) THEN
      ASM_SIMP_TAC[ARITH_RULE `j<32 ==> j<1312`] THEN W(fun (_,g) -> print_term g;print_newline ();ALL_TAC);
      ALL_TAC] in
  let cleanup i =
    apply true "wipe" [cp;rb] (i+1) THEN
    apply false "return" (`word 0xfffffffa:int32`::regs) (i+2) in
  let run z_ok hints_ok ext_is_zero =
    let mode = if ext_is_zero then normal else mk_neg normal in
    let why = if z_ok then `F` else `T` in
    let mu = if ext_is_zero then
        `num_of_bytelist(mldsa_h (APPEND (mldsa_h (list_of_seq key 1312) 64) (APPEND p m)) 64)`
      else `external_mu:num` in
    RULE_ASSUM_TAC(fun th -> if concl th=mode then th else REWRITE_RULE[ASSUME mode] th) THEN
    pick "z" (SPECL (pcsp @ [`sig:int32`;why]) MLDSA_VERIFY_INTERNAL_44_DECODE_Z) THEN
    (if z_ok then
       (if ext_is_zero then
          pick "mu" (SPECL (pcsp @ [`pk:int32`;`pre:int32`;`LENGTH(p:byte list)`;
            `msg:int32`;`LENGTH(m:byte list)`;`mc:int32`;`mr:int32`])
            (MATCH_MP (SPECL ft MLDSA_VERIFY_INTERNAL_44_MESSAGE_MU) fill))
        else pick "mu" (SPECL (pcsp @ [`msg:int32`])
          (MATCH_MP (SPECL [`mc:int32`;`ea:int32`;`el:num`;`ev:num`] MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU) copy))) THEN
       pick "mid" (SPECL (pcsp @ [`pk:int32`;`sig:int32`;rho;`key:num->byte`;z;c;hb;`mr:int32`])
          (MATCH_MP (SPECL mt MLDSA_VERIFY_INTERNAL_44_MIDDLE) (CONJ copy fill)))
     else ALL_TAC) THEN
    (if z_ok && hints_ok then
       pick "hash" (SPECL (pcsp @ [`base:int32`;`ra:int32`])
         (MATCH_MP (SPECL ft MLDSA_VERIFY_INTERNAL_44_HASH_AND_ABI_RETURN) fill))
     else pick "wipe" (SPECL pcsp (MATCH_MP (SPECL ft MLDSA_VERIFY_INTERNAL_44_WIPE) fill)) THEN
          pick "return" (SPECL [`pc:num`;`base:int32`;`ra:int32`] MLDSA_VERIFY_INTERNAL_44_RETURN)) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;C_RETURN] THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [state 0;`pc:num`;cp;ms;rb] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    apply true "z" [zk;cp;ms;rb] 1 THEN
    (if z_ok then
       (if ext_is_zero then
          establish_memory 1 `pk:int32` `1312` `key:num->byte` THEN
          apply true "mu" [pk;`p:byte list`;`m:byte list`] 2
        else apply true "mu" [`ext:int32`;`external_mu:num`;ms;rb] 2) THEN
       establish_memory 2 `pk:int32` `32` `key:num->byte` THEN
       establish_memory 2 `word_add sp (word 0x5c40):int32` `32` `sg:num->byte` THEN
       apply true "mid" [] 3 THEN
       (if hints_ok then
          establish_memory 3 `word_add sp (word 0x5ca0):int32` `768` rows THEN
          apply true "hash" ([mu;mk_comb(`num_of_bytelist:byte list->num`,
             list_mk_icomb "list_of_seq" [rows;`768`]);`sg:num->byte`;`mc:int32`;`mr:int32`] @ regs) 4
        else cleanup 3)
     else cleanup 1) THEN
    RULE_ASSUM_TAC(REWRITE_RULE(map (fun n -> WORD_RULE(vsubst
       [mk_small_numeral n,`n:num`;mk_small_numeral(5072-n),`d:num`]
       `word_sub sp (word n):int32 = word_add (word_sub sp (word 5072)) (word d)`))
      [16;320;576])) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(model::mldsa_verify44_mu::LET_DEF::LET_END_DEF::APPEND::GSYM APPEND_ASSOC::norm) THEN
    REPEAT CONJ_TAC THEN TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN W(fun (_,g) -> print_term g;print_newline ();ALL_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
  STRIP_TAC THEN ASM_CASES_TAC normal THENL
   [ASM_CASES_TAC znorm THENL [ASM_CASES_TAC good THENL [run true true true;run true false true];run false false true];
    ASM_CASES_TAC znorm THENL [ASM_CASES_TAC good THENL [run true true false;run true false false];run false false false]]);;
