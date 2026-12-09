(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/calls.ml";;

(* The ninth argument is on the stack. 65 and 87 use nonce 255 for the
   spare fourth lane. That lane must be included in sampler termination
   and declassification even though its polynomial is discarded. *)
let mldsa_rv32_keypair_eta_call level first call nonces dest live first_group =
  let num = mk_small_numeral and sp = `sp:int32` in
  let addr base i = if i=0 then base else vsubst [base,`p:int32`;num i,`off:num`] `word_add p (word off):int32` in
  let local = addr sp in
  let ip n = vsubst[num n,`off:num`] `word(pc+off):int32` in
  let target,seed,first_poly,packoff = match level with
   | 44 -> layout "mldsa44_poly_uniform_eta_4x",0x10c0,`S11`,512 | 65 ->
     layout "mldsa65_poly_uniform_eta_4x",0x14c0,`S10`,768
   | 87 -> layout "mldsa87_poly_uniform_eta_4x",0x1cc0,`S2`,800 | _ -> failwith "keypair level" in
  let rd r v = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v) in
  let wr n = mk_icomb(`word:num->int32`,num n) in
  let pre = list_mk_conj(rd `PC` (ip first) :: rd `SP` sp :: map (uncurry rd) live) in
  let spill = first_group && level=87 in
  let nonce3 = el 3 nonces in
  let arguments = mk_list(map local dest @ [local seed] @ map wr (fst(chop_list 3 nonces)),`:int32`) in
  let saved = if first_group then
    [rd `S8` (local seed); rd `S6` (local 1056); rd `S5` (local 2080);rd `S4` (local 3104);
     rd first_poly (local 32);rd `S3` (addr `sk:int32` packoff)] @
    (if spill then [vsubst[addr `sk:int32` 128,`p:int32`] `read(memory :> bytes32(word_add sp (word 24))) s = p:int32`]
     else [rd `S7` (addr `sk:int32` 128)])
    else [] in
  let post = list_mk_conj([rd `PC` (ip target);rd `RA` (ip(call+4));
                           list_mk_icomb "C_ARGUMENTS" [arguments;`s:riscvstate`];
                           vsubst[num nonce3,`nonce:num`] `read(memory :> bytes32 sp) s = word nonce`] @ saved) in
  let changed = if first_group then [`S8`;`S3`;`S4`;`S5`;`S6`;first_poly] @ (if spill then [] else [`S7`])
    else if nonce3=255 then (if level=65 then [`S9`;`S11`] else [`S7`;`S9`;`S10`;`S11`]) else [] in
  let regs = mk_list([`PC`;`RA`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`] @ changed,`:(riscvstate,int32)component`) in
  let events = mk_list([vsubst[ip call,`site:int32`; ip target,`dst:int32`] `EventJump(site:int32,dst,T)`;
                        `EventStore(sp:int32,4)`] @ (if spill then [`EventStore(word_add sp (word 24):int32,4)`] else []),
                       `:32 address_uarch_event`) in
  let mem = mk_list([`memory :> bytes32 sp`] @ (if spill then [`memory :> bytes32(word_add sp (word 24))`] else []),
                    `:(riscvstate,int32)component`) in
  let stmt = vsubst[mk_abs(`s:riscvstate`,pre),`STARTREGS:riscvstate->bool`;
                    mk_abs(`s:riscvstate`,post),`CALLREGS:riscvstate->bool`;
                    regs,`regs:((riscvstate,int32)component)list`; mem,`regions:((riscvstate,int32)component)list`;
                    events,`es:(32 address_uarch_event)list`; num(if spill then 28 else 4),`len:num`]
   `aligned 4 (word pc:int32) /\ aligned 4 (sp:int32) /\ nonoverlapping (sp,len) (word pc,libmldsa_size)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\ STARTREGS s /\ read events s = e)
     (\s. CALLREGS s /\ read events s = APPEND es e)
     (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
      MAYCHANGE (regions:((riscvstate,int32)component)list))` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_keypair_eta_call_" ^ string_of_int call) (first,call+4) in
  let n = (call-first)/4 in
  let variables = [`pc:num`;sp;`e:(32 address_uarch_event)list`] @ (if first_group then [`sk:int32`] else []) in
  prove(list_mk_forall(variables,stmt), REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--n) THEN RV32_JALR_STEP_TAC exec (ip target) (n+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[C_ARGUMENTS;APPEND] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let mldsa_eta_buffers = [32;1056;2080;3104];;

let mldsa_eta_local r off = r,vsubst[mk_small_numeral off,`off:num`] `word_add sp (word off):int32`;;

let mldsa_eta_saved seed = map (uncurry mldsa_eta_local) [`S6`,1056;`S5`,2080;`S4`,3104;`S8`,seed];;

let MLDSA44_KEYPAIR_ETA_CALL_1  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 44 0x997c 0x99d0
  [4;5;6;7] mldsa_eta_buffers [`S1`,`sk:int32`] true);;

let MLDSA44_KEYPAIR_ETA_CALL_2  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 44 0x9a14 0x9a40
  [0;1;2;3] mldsa_eta_buffers (mldsa_eta_saved 0x10c0) false);;

let MLDSA65_KEYPAIR_ETA_CALL_1  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 65 0xe298 0xe2ec
  [7;8;9;10] mldsa_eta_buffers [`S1`,`sk:int32`] true);;

let MLDSA65_KEYPAIR_ETA_CALL_2  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 65 0xe330 0xe368
  [4;5;6;255] [4128;32;1056;2080] (map (uncurry mldsa_eta_local) [`S10`,32;`S6`,1056;`S5`,2080;`S8`,0x14c0]) false);;

let MLDSA65_KEYPAIR_ETA_CALL_3  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 65 0xe39c 0xe3c8
  [0;1;2;3] mldsa_eta_buffers (mldsa_eta_saved 0x14c0) false);;

let MLDSA87_KEYPAIR_ETA_CALL_1  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 87 0x12b54 0x12bac
  [11;12;13;14] mldsa_eta_buffers [`S1`,`sk:int32`] true);;

let MLDSA87_KEYPAIR_ETA_CALL_2  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 87 0x12bf0 0x12c1c
  [7;8;9;10] mldsa_eta_buffers (mldsa_eta_saved 0x1cc0) false);;

let MLDSA87_KEYPAIR_ETA_CALL_3  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 87 0x12c60 0x12cac
  [4;5;6;255] [4128;5152;6176;32] (map (uncurry mldsa_eta_local) [`S2`,32;`S8`,0x1cc0]) false);;

let MLDSA87_KEYPAIR_ETA_CALL_4  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_eta_call 87 0x12ce0 0x12d08
  [0;1;2;3] mldsa_eta_buffers ((`S7`,`word 3:int32`)::mldsa_eta_saved 0x1cc0) false);;
