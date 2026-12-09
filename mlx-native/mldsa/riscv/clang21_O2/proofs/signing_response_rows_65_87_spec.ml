(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_z_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_store_z_65_87_spec.ml";;

(* count passing rows are packed. If count is smaller than lanes, the
   next norm test branches to cleanup before writing that row. *)
let mldsa_signing_z_rows level lanes ctlen sigbytes bound entry reject
    (s1off,yoff,choff,dstoff,tmpoff) idx src1 srcy status limit gate store count =
  let rows=0--(min (lanes-1) count) and passed=0--(count-1) in
  let n=mk_small_numeral in
  let layout=vsubst[n entry,`entry:num`;n bound,`bound:num`;n lanes,`lanes:num`;
    n sigbytes,`sigbytes:num`;n(yoff+1024*lanes+ctlen),`framebytes:num`;
    n choff,`choff:num`;n dstoff,`dstoff:num`;n tmpoff,`tmpoff:num`;
    limit,`limit:(riscvstate,int32)component`;status,`status:(riscvstate,int32)component`;
    idx,`idx:(riscvstate,int32)component`;src1,`src1:(riscvstate,int32)component`;srcy,`srcy:(riscvstate,int32)component`] in
  let p off i=vsubst[n(off+1024*i),`off:num`] `word_add sp (word off):int32` in
  let at i = vsubst[n i,`row:num`;n(s1off+1024*i),`skoff:num`;
                    n(yoff+1024*i),`yoff:num`;n(ctlen+640*i),`off:num`] in
  let source i = at i `(!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word skoff)) (word(4*j)))) s =
                         mld_poly_of s1hat row j) /\
                       (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word yoff)) (word(4*j)))) s =
                         mld_poly_of y row j)` in
  let z i = at i `mld_sign_z s1hat cphat y row` in
  let ok i = layout(at i `mld_poly_chknorm (mld_sign_z s1hat cphat y row) (word bound) = word 0`) in
  let data i = at i `!j. j<640 ==> read(memory :> bytes8(word_add (word_add sig (word off)) (word j))) s =
                                    mld_polyz_pack_19 (mld_sign_z s1hat cphat y row) j` in
  let key = `s1hat:num->int32` and chal = `cphat:num->int32` and mask = `y:num->int32` in
  let pred vs ts = list_mk_abs(vs,if ts=[] then `T` else list_mk_conj ts) in
  let inputs = pred [`sp:int32`;key;mask;`s:riscvstate`] (map source rows) in
  let outputs = pred [`sig:int32`;key;chal;mask;`s:riscvstate`] (map data passed) in
  let checks = pred [key;chal;mask] (map (fun i -> if i=count then mk_neg(ok i) else ok i) rows) in
  let stmt = layout(vsubst[inputs,mk_var("input",type_of inputs);outputs,mk_var("out",type_of outputs);
                    checks,mk_var("gates",type_of checks);
                    n(if count=lanes then entry+264 else reject),`next:num`]
   `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !pc sp sig mf rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
     PAIRWISE nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 48),48] /\
     ALLPAIRS nonoverlapping [sig,sigbytes;sp,framebytes;word_sub sp (word 48),48] [word pc,libmldsa_size;ea,el]
     ==> ?delta. !e (s1hat:num->int32) (cphat:num->int32) (y:num->int32). gates s1hat cphat y ==>
       ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read S1 s = sig /\ read S4 s = word bound /\ read limit s = (word lanes:int32) /\
             input sp s1hat y s /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word choff)) (word(4*j)))) s = cphat j) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+next) /\ read status s = (word 0xffffffff:int32) /\ out sig s1hat cphat y s /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [sp,framebytes;sig,sigbytes;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                [sig,sigbytes;word_add sp (word dstoff),1024;word_add sp (word tmpoff),1024;word_sub sp (word 48),48])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [status;idx;src1;srcy] ,,
         MAYCHANGE [memory :> bytes(sig,sigbytes);memory :> bytes(word_add sp (word dstoff),1024);
                    memory :> bytes(word_add sp (word tmpoff),1024);memory :> bytes(word_sub sp (word 48),48)])`) in
  let exec = MLDSA_SIGNING_EXEC ("sign_response_rows_"^string_of_int level) (entry,entry+28) in
  let disjoint = ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;LET_DEF;LET_END_DEF] THEN
               REPEAT CONJ_TAC THEN FIRST [CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;NONOVERLAPPING_TAC] in
  let choose label th =
    MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV) th) THEN ANTS_TAC THENL [disjoint;DISCH_THEN(X_CHOOSE_THEN
      (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let tag prefix i = prefix ^ string_of_int i in
  let state i = mk_var(tag "s" i,`:riscvstate`) in
  let invoke name i j args =
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state j) THEN
    REMOVE_THEN (tag name i) (MP_TAC o SPECL (mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state j)::args)) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec (tag "s" (j+1)) THEN
    TRY(REPEAT CONJ_TAC THEN W(ACCEPT_TAC o WORD_RULE o snd) THEN NO_TAC) in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "copy") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    EVERY(map (fun i -> USE_THEN "copy" (fun h ->
      choose (tag "check" i) (SPECL [`pc:num`;`sp:int32`;p s1off i;p yoff i;(if i=count then `T` else `F`);`mf:num`;`rb:num`]
          (MATCH_MP (SPEC_ALL gate) h)))) rows) THEN
    EVERY(map (fun i -> choose (tag "store" i) (REWRITE_RULE[LET_DEF;LET_END_DEF]
       (SPECL [`sig:int32`;`pc:num`;`sp:int32`;n i;p s1off i;p yoff i] store))) passed) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--7) THEN
    EVERY(map (fun i -> invoke "check" i (7+2*i) [`s1hat:num->int32`;`cphat:num->int32`;`y:num->int32`;n i] THEN
      (if i=count then ALL_TAC else invoke "store" i (8+2*i) [z i;`val(mc:int32)`;`mf:num`;`rb:num`])) rows) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
      `word_sub sp (word 16):int32 = word_add (word_sub sp (word 48)) (word 32)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_sign65_z_rows  = assuming_proofs (fun () ->
  mldsa_signing_z_rows 65 5 48 3309 524092 0xeb7c 0xee30
    (0x3020,0xf420,0xc120,0xbd20,0xe020) `S8` `S9` `S10` `S7` `S11`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_ROW_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_STORE_Z_AND_ADVANCE);;

let mldsa_sign87_z_rows  = assuming_proofs (fun () ->
  mldsa_signing_z_rows 87 7 64 4627 524168 0x134a0 0x13754
    (0x4020,0x18520,0x14120,0x13d20,0x16920) `S7` `S8` `S9` `S6` `S3`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROW_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_STORE_Z_AND_ADVANCE);;
