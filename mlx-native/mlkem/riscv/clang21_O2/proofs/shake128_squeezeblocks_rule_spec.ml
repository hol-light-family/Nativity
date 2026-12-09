(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/shake128_squeezeblocks.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_extract_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "lib/riscv/image_exec.ml";;

let rv32_shake128_squeeze_trace = new_definition
 `rv32_shake128_squeeze_trace perm extract blocks (a:int32) (d:int32) pc (sp:int32) (ra:int32) =
    let ip = \n. word(pc+n):int32 in
    let st = word_add sp (word 288) in
    APPEND [EventJump(ip 0x62f0,ra,T);
            EventLoad(st,4); EventLoad(word_add st (word 4),4);
            EventLoad(word_add st (word 8),4); EventLoad(word_add st (word 12),4)]
      (APPEND
        (ENUMERATEL blocks (\i.
          CONS (EventJump(ip 0x62d8,ip (if i+1<blocks then 0x62b0 else 0x62dc),(i+1<blocks)))
           (APPEND (extract a (word_add d (word(168*i))) 0 168 pc (ip 0x62d4))
            (CONS (EventJump(ip 0x62d0,ip mlkem_keccakf1600_extract_bytes,T))
             (APPEND (perm a pc sp (ip 0x62bc))
                     [EventJump(ip 0x62b8,ip mlkem_keccakf1600_permute,T)])))))
        [EventStore(st,4); EventStore(word_add st (word 4),4);
         EventStore(word_add st (word 8),4); EventStore(word_add st (word 12),4);
         EventJump(ip 0x6284,ip 0x6288,F)])`;;

let rv32_shake128_squeezeblocks_rule blocks =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_shake128_squeezeblocks_mc
    (layout_range "mlkem_shake128_squeezeblocks") in
  let norm = REWRITE_CONV
      [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0;
       WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32 = sp /\
                  word_sub (word_add sp (word 288)) (word 288):int32 = sp`] THENC
    DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_MULT_CONV in
  let at = vsubst[mk_small_numeral blocks,`blocks:num`;
                 mk_small_numeral(168*blocks),`output_size:num`] in
  let state i = vsubst[mk_small_numeral i,`i:num`] `keccak_squeeze i (S:1600 word)` in
  let addr i = vsubst[mk_small_numeral(168*i),`n:num`] `word_add d (word n):int32` in
  let out i = vsubst[addr i,`p:int32`;state(i+1),`X:1600 word`]
    `read(memory :> bytes(p,168)) s = val(X:1600 word) MOD 2 EXP 1344` in
  let outputs = list_mk_abs([`d:int32`;`S:1600 word`;`s:riscvstate`],
    list_mk_conj(map out (0--(blocks-1)))) in
  let statement = vsubst[outputs,`outputs:int32->1600 word->riscvstate->bool`] (at
   `?f. !e a d (S:1600 word) pc mc mf mr sp ra.
       aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
       aligned 16 sp /\ aligned 4 ra /\ aligned 4 a /\
       PAIRWISE nonoverlapping [a,200;d,output_size;word_sub sp (word 304),304;word pc,libmlkem_size]
       ==> ensures riscv
         (\s. ALL (\(p,bs). bytes_loaded s p bs)
                   (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
              read PC s = word(pc+mlkem_shake128_squeezeblocks) /\ read SP s = sp /\ read RA s = ra /\
              C_ARGUMENTS [d;word blocks;a] s /\
              read(memory :> wbytes a) s = S /\ read events s = e)
         (\s. read PC s = ra /\ read(memory :> wbytes a) s = keccak_squeeze blocks S /\
              outputs d S s /\
              (?es. read events s = APPEND es e /\ es = f a d pc (word_sub sp (word 304)) ra /\
                    memaccess_inbounds es
                     [a,200;d,output_size;word_sub sp (word 304),304;
                      word(pc+rodata_mlk_KeccakF_RoundConstants),192]
                     [a,200;d,output_size;word_sub sp (word 304),304]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,200);memory :> bytes(d,output_size);
                     memory :> bytes(word_sub sp (word 304),304)])`) in
  let statement = rhs(concl(BETA_RULE(REFL statement))) in
  let choose name th =
    let v,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC name) th in
  let step = RV32_IMAGE_STEPS_TAC exec in
  let route name n = RV32_JALR_STEP_TAC exec
    (vsubst[mk_small_numeral(layout name),`entry:num`] `word(pc+entry):int32`) n in
  let call label rewrites args n = USE_THEN label(fun th ->
    KECCAK_IMAGE_CALL_TAC ~rewrites exec th args n) in
  let squeeze_steps =
    itlist (fun eq steps ->
      REWRITE_RULE (keccak_squeeze::steps)
        (AP_THM (AP_TERM `keccak_squeeze` eq) `S:1600 word`)::steps)
      [ARITH_RULE `3 = SUC 2`;ARITH_RULE `2 = SUC 1`;ARITH_RULE `1 = SUC 0`]
      [CONJUNCT1 keccak_squeeze] in
  let enumerate =
    itlist (fun eq steps ->
      REWRITE_RULE (ENUMERATEL::steps)
        (AP_THM (AP_TERM `ENUMERATEL:num->(num->(32 address_uarch_event)list)->(32 address_uarch_event)list` eq)
                `g:num->(32 address_uarch_event)list`)::steps)
      [ARITH_RULE `3 = SUC 2`;ARITH_RULE `2 = SUC 1`;ARITH_RULE `1 = SUC 0`] [] in
  let common = [`pc:num`;`mc:num`;`mf:num`;`mr:num`] in
  let rec loop i n =
    if i=blocks then step(n--(n+5)) else
    step[n;n+1] THEN route "mlkem_keccakf1600_permute" (n+2) THEN
    call "perm" (KECCAK_READ_STATE::squeeze_steps) ([`read events s`;`a:int32`;state i] @ common @
      [`read SP s`;`read RA s`]) (n+3) THEN
    step((n+4)--(n+8)) THEN route "mlkem_keccakf1600_extract_bytes" (n+9) THEN
    call "extract" ([KECCAK_READ_STATE;WORD_ADD_0;DIV_1;EXP;MULT_CLAUSES] @ squeeze_steps)
      ([`read events s`;`a:int32`;addr i;`0`;`168`;state(i+1)] @ common @
       [`read RA s`]) (n+10) THEN
    step[n+11] THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN step[n+12] THEN loop (i+1) (n+13) in
  prove(statement,
    choose "perm" MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    choose "extract" MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) ->
      let witness name = find (fun v -> name_of v = name) (frees(concl(assoc name asl))) in
      EXISTS_TAC(list_mk_icomb "rv32_shake128_squeeze_trace"
        [witness "perm";witness "extract";mk_small_numeral blocks])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`d:int32`;`S:1600 word`;                        `pc:num`;`mc:num`;`mf:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC 304 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    CONV_TAC norm THEN
    REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;KECCAK_READ_STATE] THEN
    STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) [`S0`;`S1`;`S2`] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    step(1--11) THEN loop 0 12 THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(ARITH_RULE `8*168=1344`::squeeze_steps) THEN
    W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts body)))) THEN
    REWRITE_TAC([rv32_shake128_squeeze_trace;LET_DEF;LET_END_DEF;ENUMERATEL;APPEND;APPEND_NIL] @ enumerate) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC norm THEN
    REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let RV32_SHAKE128_SQUEEZE_1_FULL = assuming_proofs (fun () -> rv32_shake128_squeezeblocks_rule 1);;
let RV32_SHAKE128_SQUEEZE_3_FULL = assuming_proofs (fun () -> rv32_shake128_squeezeblocks_rule 3);;
