(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_z_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_store_z_44_spec.ml";;

(* count is the public number of passing z checks. The failing row
   branches before packing. Later rows need no norm hypothesis. *)
let mldsa_sign44_z_rows count =
  let gates = [MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_AND_NORM_GATE;
               MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_AND_NORM_GATE;
               MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_AND_NORM_GATE;
               MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_AND_NORM_GATE]
  and stores = [MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z0;
                MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z1;
                MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z2;
                MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z3] in
  let rows = 0--(min 3 count) and passed = 0--(count-1) in
  let n = mk_small_numeral in
  let at i = vsubst[n i,`row:num`;n(0x2020+1024*i),`skoff:num`;
                    n(0x9c20+1024*i),`yoff:num`;n(32+576*i),`off:num`] in
  let source i = at i `(!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word skoff)) (word(4*j)))) s =
                         mld_poly_of s1hat row j) /\
                       (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word yoff)) (word(4*j)))) s =
                         mld_poly_of y row j)` in
  let z i = at i `mld_sign_z s1hat cphat y row` in
  let ok i = at i `mld_poly_chknorm (mld_sign_z s1hat cphat y row) (word 130994) = word 0` in
  let data i = at i `!j. j<576 ==> read(memory :> bytes8(word_add (word_add sig (word off)) (word j))) s =
                                    mld_polyz_pack_17 (mld_sign_z s1hat cphat y row) j` in
  let key = `s1hat:num->int32` and chal = `cphat:num->int32` and mask = `y:num->int32` in
  let pred vs ts = list_mk_abs(vs,if ts=[] then `T` else list_mk_conj ts) in
  let inputs = pred [`sp:int32`;key;mask;`s:riscvstate`] (map source rows) in
  let outputs = pred [`sig:int32`;key;chal;mask;`s:riscvstate`] (map data passed) in
  let checks = pred [key;chal;mask] (map (fun i -> if i=count then mk_neg(ok i) else ok i) rows) in
  let stmt = vsubst[inputs,mk_var("input",type_of inputs);outputs,mk_var("out",type_of outputs);
                    checks,mk_var("gates",type_of checks);
                    n(if count=4 then 0xa748 else 0xa918),`next:num`]
   `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !pc sp sig mf rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
     PAIRWISE nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] /\
     ALLPAIRS nonoverlapping [sig,2420;sp,0xac40;word_sub sp (word 48),48] [word pc,libmldsa_size;ea,el]
     ==> ?delta. !e (s1hat:num->int32) (cphat:num->int32) (y:num->int32). gates s1hat cphat y ==>
       ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
             read PC s = word(pc+0xa3c0) /\ read SP s = sp /\ read S1 s = sig /\ read S6 s = word 130994 /\
             read S11 s = word_add sp (word 0x2420) /\
             read(memory :> bytes32(word_add sp (word 24))) s = word_add sp (word 0x2820) /\
             read(memory :> bytes32(word_add sp (word 20))) s = word_add sp (word 0xa420) /\
             read(memory :> bytes32(word_add sp (word 16))) s = word_add sp (word 0x2c20) /\
             read(memory :> bytes32(word_add sp (word 12))) s = word_add sp (word 0xa820) /\
             input sp s1hat y s /\
             (!j. j<256 ==> read(memory :> bytes32(word_add (word_add sp (word 0x7520)) (word(4*j)))) s = cphat j) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+next) /\ read S10 s = word 0xffffffff /\ out sig s1hat cphat y s /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [sp,0xac40;sig,2420;word_sub sp (word 48),48;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                [sig,2420;word_add sp (word 0x7120),1024;word_add sp (word 0x8c20),1024;word_sub sp (word 48),48])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S10] ,,
         MAYCHANGE [memory :> bytes(sig,2420);memory :> bytes(word_add sp (word 0x7120),1024);
                    memory :> bytes(word_add sp (word 0x8c20),1024);memory :> bytes(word_sub sp (word 48),48)])` in
  let exec = MLDSA_SIGNING_EXEC "sign_response_rows" (0xa3c0,0xa3c4) in
  let layout = ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;LET_DEF;LET_END_DEF] THEN
               REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC in
  let choose label th =
    MP_TAC th THEN ANTS_TAC THENL [layout;DISCH_THEN(X_CHOOSE_THEN
      (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label))] in
  let tag prefix i = prefix ^ string_of_int i in
  let state i = mk_var(tag "s" i,`:riscvstate`) in
  let invoke name i j args =
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state j) THEN
    REMOVE_THEN (tag name i) (MP_TAC o SPECL (mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state j)::args)) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec (tag "s" (j+1)) in
  prove(rhs(concl(DEPTH_CONV BETA_CONV stmt)),
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "copy") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    EVERY(map (fun i -> USE_THEN "copy" (fun h ->
      choose (tag "check" i) (SPECL [`pc:num`;`sp:int32`;(if i=count then `T` else `F`);`mf:num`;`rb:num`]
          (MATCH_MP (SPEC_ALL(el i gates)) h)))) rows) THEN
    EVERY(map (fun i -> choose (tag "store" i) (REWRITE_RULE[LET_DEF;LET_END_DEF]
       (SPECL [`sig:int32`;`pc:num`;`sp:int32`] (el i stores)))) passed) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN
    EVERY(map (fun i -> invoke "check" i (2*i) [`s1hat:num->int32`;`cphat:num->int32`;`y:num->int32`] THEN
      (if i=count then ALL_TAC else invoke "store" i (2*i+1) [z i;`val(mc:int32)`;`mf:num`;`rb:num`])) rows) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
      `word_sub sp (word 16):int32 = word_add (word_sub sp (word 48)) (word 32)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z_ROWS  = assuming_proofs (fun () ->
  map mldsa_sign44_z_rows (0--4));;
