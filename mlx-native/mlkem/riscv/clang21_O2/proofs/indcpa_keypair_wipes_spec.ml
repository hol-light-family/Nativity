(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_INDCPA_KEYPAIR_WIPES_RULE ?(functional=false) k =
  let entry,finish,calls,reg = match k with
    | 2 -> 0x8af8,0x8ba0,[0x8b08;0x8b1c;0x8b30;0x8b48;0x8b60;0x8b7c;0x8b98],`read S7 s = word 1`
    | 3 -> 0xbeec,0xbfa0,[0xbefc;0xbf10;0xbf28;0xbf40;0xbf60;0xbf7c;0xbf98],`T`
    | 4 -> 0x35dc,0x36a8,[0x35ec;0x3600;0x3618;0x3634;0x3650;0x366c;0x3694],`read S3 s = word 2048`
    | _ -> failwith "RV32_INDCPA_KEYPAIR_WIPES_RULE" in
  let sec = 32+256*k and pub = 32+768*k and err = 32+1280*k and mat = 32+1792*k in
  let src = mat+512*k*k in
  let buf = [32,256*k;sec,512*k;pub,512*k;err,512*k;mat,512*k*k;src,33;src+64,64] in
  let regions = mk_list(map(fun (off,n) -> mk_pair(mk_small_numeral off,mk_small_numeral n)) buf,`:num#num`) in
  let at = vsubst[regions,`regions:(num#num)list`;mk_abs(`s:riscvstate`,reg),`live:riscvstate->bool`;
    mk_small_numeral(src+128-32),`size:num`;mk_small_numeral entry,`entry:num`;mk_small_numeral finish,`finish:num`] in
  let claim = at `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f. !e sp pc mc mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
      ALL (nonoverlapping (word_add sp (word 32),size)) [word pc,libmlkem_size;ea,el] ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ live s /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ C_RETURN s = word 0 /\
            ALL (\(off,n). !i. i < n ==> read(memory :> bytes8(word_add sp (word(off+i)))) s = word 0) regions /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
              memaccess_inbounds es [word_add sp (word 32),size;ea,el;word(pc+got_memset),4]
                                    [word_add sp (word 32),size]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 32),size)])` in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(k*256) ^ "_indcpa_keypair_derand") in
  let norm = REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC DEPTH_CONV WORD_NUM_RED_CONV in
  let rec simulate j first = function
    | [] -> RV32_IMAGE_STEPS_TAC exec (first--((finish-entry)/4+j))
    | site::more ->
      let i = (site-entry)/4+1+j in
      let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
      RV32_IMAGE_STEPS_TAC exec (first--(i-1)) THEN
      RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` i THEN
      RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS state THEN
      FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET o
                  check(free_in state o concl)) THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN
      RV32_RANDOM_CALL_TAC exec "wipe" ((if functional then [] else [`read events s`]) @ [`pc:num`;`read A0 s`;`word 0:int32`;
                                        `read A2 s`;`read RA s`]) (i+1) THEN simulate (j+1) (i+2) more in
  prove(rv32_keypair_block_stmt functional claim, REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      let spec = if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL in
      RV32_KEYPAIR_BIND_BLOCK "wipe" (MATCH_MP(SPEC_ALL spec) lib)) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;C_RETURN] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN simulate 0 1 calls THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_WIPES_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE 2);;
let RV32_INDCPA_KEYPAIR_WIPES_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE 3);;
let RV32_INDCPA_KEYPAIR_WIPES_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE 4);;
