(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/calls.ml";;

needs "riscv/proofs/consttime.ml";;

(* Prepare four 34-byte SHAKE inputs and four coefficient arrays. The
   32-byte prefixes survive these instructions. Input i of a row ends
   with the column byte followed by the row byte, in that order. *)
let mldsa44_matrix_call row first call live =
  let num = mk_small_numeral in
  let addr p i = if i=0 then p else list_mk_icomb "word_add" [p;mk_icomb(`word:num->int32`,num i)] in
  let sp = `sp:int32` and mat = `mat:int32` in
  let slot i = addr sp (32+64*i) in
  let args = mk_list(map (fun i -> addr mat (1024*(4*row+i))) (0--3) @ [sp],`:int32`) in
  let stores = map (fun i -> mk_icomb(`EventStore:int32#num->32 address_uarch_event`,mk_pair(slot i,`2`))) (rev(0--3)) in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let events = mk_list(mk_icomb(`EventJump:int32#int32#bool->32 address_uarch_event`,
                                 mk_pair(ip call,mk_pair(ip
                                   (layout "mldsa_poly_uniform_4x"),`T`))) ::
                                   stores,`:32 address_uarch_event`) in
  let tag i = vsubst[slot i,`p:int32`; num(256*row+i),`tag:num`]
                   `read(memory :> bytes16 p) (s:riscvstate) = word tag` in
  let pc_read n = mk_eq(list_mk_icomb "read" [`PC`;`s:riscvstate`],ip n) in
  let lr r n = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],mk_icomb(`word:num->int32`,num n)) in
  let pre = list_mk_conj([pc_read first; `read SP s = sp`; `read S1 s = mat`] @ map (uncurry lr) live) in
  let live_out = match row with
    | 0 -> [`read S2 s = sp`;lr `S3` 3]
    | 1 -> [lr `S3` 7;lr `S4` 5]
    | 2 -> [lr `S4` 10240]
    | _ -> [lr `S3` 14336] in
  let post = list_mk_conj([pc_read (layout "mldsa_poly_uniform_4x");
    mk_eq(`read RA s:int32`, ip(call+4));
                         list_mk_icomb "C_ARGUMENTS" [args;`s:riscvstate`]] @ live_out @ map tag (0--3)) in
  let stm = vsubst[mk_abs(`s:riscvstate`,pre),`STARTREGS:riscvstate->bool`;
                   mk_abs(`s:riscvstate`,post),`POST:riscvstate->bool`; events,`es:(32 address_uarch_event)list`;
                   mk_list([`PC`;`RA`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`] @
                     (match row with 0 -> [`S2`;`S3`] | 1 -> [`S3`;`S4`] | 2 -> [`S4`] | _ -> [`S3`]),
                     `:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`]
   `aligned 4 (word pc:int32) /\ aligned 2 sp /\ nonoverlapping (sp,256) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\ STARTREGS s /\ read events s = e)
     (\s. POST s /\ read events s = APPEND es e /\ memaccess_inbounds es [] [sp,256])
     (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes16(word_add sp (word 32)); memory :> bytes16(word_add sp (word 96));
                 memory :> bytes16(word_add sp (word 160)); memory :> bytes16(word_add sp (word 224))])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa44_matrix_call_" ^ string_of_int row) (first,call+4) in
  let n = (call-first)/4 in
  prove(list_mk_forall([`pc:num`;sp;mat;`e:(32 address_uarch_event)list`],stm),
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_uniform_4x):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS; APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN
    ((CONV_TAC WORD_RULE THEN NO_TAC) ORELSE DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC));;

let MLDSA44_MATRIX_EXPAND_ROW_0_CALL  = assuming_proofs (fun () ->
  mldsa44_matrix_call 0 0x951c 0x9558 []);;

let MLDSA44_MATRIX_EXPAND_ROW_1_CALL  = assuming_proofs (fun () ->
  mldsa44_matrix_call 1 0x955c 0x95ac [`S3`,3]);;

let MLDSA44_MATRIX_EXPAND_ROW_2_CALL  = assuming_proofs (fun () ->
  mldsa44_matrix_call 2 0x95b0 0x9600 [`S4`,5]);;

let MLDSA44_MATRIX_EXPAND_ROW_3_CALL  = assuming_proofs (fun () ->
  mldsa44_matrix_call 3 0x9604 0x9654 [`S3`,7]);;

(* 65 and 87 compute the quotient and remainder of each flat index in
   registers, then pass four adjacent polynomials. Here g counts groups
   of four. The instruction sequences use different constant divisors. *)
let mldsa_matrix_group_call level cols groups mul first call =
  let num = mk_small_numeral in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let index i = vsubst[num i,`lane:num`] `4*g + lane` in
  let addr i = vsubst[num i,`off:num`] `word_add sp (word off):int32` in
  let arg i = vsubst[index i,`n:num`] `word_add mat (word(1024*n)):int32` in
  let tags i =
    let sub = vsubst[index i,`n:num`;num cols,`cols:num`;addr(32+64*i),`lo:int32`;addr(33+64*i),`hi:int32`] in
    sub `read(memory :> bytes8 lo) (s:riscvstate) = word(n MOD cols) /\
         read(memory :> bytes8 hi) s = word(n DIV cols)` in
  let offsets = flat(map (fun i -> [32+64*i;33+64*i]) (0--3)) in
  let events = mk_list(vsubst[ip call,`atpc:int32`] `EventJump(atpc,word(pc + mldsa_poly_uniform_4x):int32,T)` ::
    map (fun i -> vsubst[addr i,`p:int32`] `EventStore(p:int32,1)`) (rev offsets),`:32 address_uarch_event`) in
  let args = mk_list(map arg (0--3) @ [`sp:int32`],`:int32`) in
  let mem = mk_list(map (fun i -> vsubst[addr(32+64*i),`p:int32`] `memory :> bytes16 p`) (0--3),
                    `:(riscvstate,int16)component`) in
  let stm = vsubst[num groups,`groups:num`; num mul,`mul:num`; ip first,`start:int32`;
                   ip(call+4),`ra:int32`; args,`args:int32 list`;events,`es:(32 address_uarch_event)list`;
                   mk_abs(`s:riscvstate`,list_mk_conj(map tags (0--3))),`TAGS:riscvstate->bool`;
                   mem,`regions:((riscvstate,int16)component)list`]
   `g < groups /\ aligned 4 (word pc:int32) /\ nonoverlapping (sp,256) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = start /\ read SP s = sp /\ read S1 s = mat /\
          read A0 s = word(4*g) /\ read S2 s = word mul /\ read events s = e)
     (\s. read PC s = word(pc + mldsa_poly_uniform_4x) /\ read RA s = ra /\ C_ARGUMENTS args s /\ TAGS s /\
          read S4 s = word(4*g) /\ read events s = APPEND es e /\ memaccess_inbounds es [] [sp,256])
     (MAYCHANGE [PC;RA;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3;T4;T5;S4] ,,
      MAYCHANGE [events] ,, MAYCHANGE (regions:((riscvstate,int16)component)list))` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_matrix_group_call") (first,call+4) in
  let n = (call-first)/4 in
  let cases = ARITH_RULE(mk_imp(mk_binop `(<):num->num->bool` `g:num` (num groups),
    list_mk_disj(map (fun i -> mk_eq(`g:num`,num i)) (0--(groups-1))))) in
  prove(list_mk_forall([`g:num`;`pc:num`;`sp:int32`;`mat:int32`;`e:(32 address_uarch_event)list`],stm),
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_uniform_4x):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS; APPEND] THEN
    REPEAT CONJ_TAC THEN TRY (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) THEN
    FIRST_ASSUM (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP cases) THEN
    CONV_TAC(DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC NUM_RED_CONV)) THEN
    TRY (CONV_TAC WORD_RULE));;

let MLDSA65_MATRIX_EXPAND_GROUP_CALL  = assuming_proofs (fun () ->
  mldsa_matrix_group_call 65 5 7 205 0xdde4 0xdeec);;

let MLDSA87_MATRIX_EXPAND_GROUP_CALL  = assuming_proofs (fun () ->
  mldsa_matrix_group_call 87 7 14 37 0x12644 0x1279c);;

(* The two entries after the seven four-lane groups of ML-DSA-65 use
   the scalar sampler: columns 3 and 4 of row 5. *)
let mldsa65_matrix_tail_call col first call =
  let num = mk_small_numeral in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let stm = vsubst[ip first,`start:int32`; ip call,`branch:int32`; ip(call+4),`ra:int32`;
                   num(5*256+col),`tag:num`; num(1024*(25+col)),`offset:num`]
   `aligned 4 (word pc:int32) /\ aligned 2 sp /\ nonoverlapping (sp,256) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = start /\ read SP s = sp /\ read S1 s = mat /\ read events s = e)
     (\s. read PC s = word(pc + mldsa_poly_uniform) /\ read RA s = ra /\
          C_ARGUMENTS [word_add mat (word offset);sp] s /\
          read(memory :> bytes16(word_add sp (word 32))) s = word tag /\
          read events s = CONS (EventJump(branch,word(pc + mldsa_poly_uniform),T))
                            (CONS (EventStore(word_add sp (word 32),2)) e))
     (MAYCHANGE [PC;RA;A0;A1;S2] ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes16(word_add sp (word 32))])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa65_matrix_tail_" ^ string_of_int col) (first,call+4) in
  let n = (call-first)/4 in
  prove(list_mk_forall([`pc:num`;`sp:int32`;`mat:int32`;`e:(32 address_uarch_event)list`],stm),
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_uniform):int32` (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

let MLDSA65_MATRIX_EXPAND_TAIL_28_CALL  = assuming_proofs (fun () ->
  mldsa65_matrix_tail_call 3 0xdef8 0xdf14);;

let MLDSA65_MATRIX_EXPAND_TAIL_29_CALL  = assuming_proofs (fun () ->
  mldsa65_matrix_tail_call 4 0xdf18 0xdf34);;
