(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/calls.ml";;
needs "lib/riscv/image_memory.ml";;

(* Offsets in sites locate the JALR instructions relative to the wrapper
   entry. Every call but the last returns to the following instruction.
   The last call receives the caller's RA after restoring the spill frame.
   Events in the machine state are stored in reverse execution order. *)

let rv32_polyvec_call_trace ?frame full lo target sites buffers spills =
  let f = mk_var("f",type_of(fst(dest_exists(concl full)))) in
  let at n = vsubst [mk_small_numeral n,`offset:num`] `pc + offset` in
  let addr n = mk_comb(`word:num->int32`,at n) in
  let shifted base n = if n = 0 then base else
    vsubst [base,`p:int32`; mk_small_numeral n,`n:num`] `word_add p (word n):int32` in
  let stack_events op = map (fun n ->
    let offset = match frame with None -> n | Some depth -> depth + n in
    vsubst [mk_small_numeral offset,`n:num`] op) spills in
  let loads = stack_events `EventLoad(word_add sp (word n):int32,4)`
  and stores = stack_events `EventStore(word_add sp (word n):int32,4)` in
  let rec calls j prior = function
    | [] -> prior
    | site::more ->
      let jump = vsubst [addr(lo + site),`src:int32`; addr target,`dst:int32`]
                    `EventJump(src:int32,dst,T)` in
      let ret = if more = [] then `ra:int32` else addr(lo + site + 4) in
      let args = map (fun (base,stride) -> shifted base (j * stride)) buffers in
      let context = match frame with
        | None -> [at target;ret]
        | Some 0 -> [`pc:num`;ret]
        | Some _ -> [`pc:num`;shifted `sp:int32` (if more = [] then 16 else 0);ret] in
      let call = list_mk_comb(f,args @ context) in
      let events = if j = 0 then stores else if more = [] then loads else [] in
      let prefix = itlist (fun ev tl -> list_mk_icomb "CONS" [ev;tl])
                          (jump::events) prior in
      calls (j+1) (list_mk_icomb "APPEND" [call;prefix]) more in
  list_mk_abs(map fst buffers @ [`pc:num`;`sp:int32`;`ra:int32`],
              calls 0 `[]:(32 address_uarch_event)list` sites);;

let RV32_POLYVEC_IMAGE_STEPS_TAC image_reads exec callee sites args =
  let target = vsubst [mk_small_numeral callee,`off:num`] `word(pc+off):int32` in
  let rec steps j start = function
    | [] -> ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
    | site::more ->
      let jump = site / 4 + 1 + j in
      let state = mk_var("s" ^ string_of_int jump,`:riscvstate`) in
      RV32_IMAGE_STEPS_TAC exec (start--(jump-1)) THEN
      RV32_JALR_STEP_TAC exec target jump THEN
      RISCV_RESTORE_IMAGE_TAC image_reads state THEN
      USE_THEN "callee" (fun th -> MP_TAC(SPECL
        (map (vsubst [state,`s:riscvstate`]) (args j)) th)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN
        REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
      RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(jump+1)) THEN
      steps (j+1) (jump+2) more in
  steps 0 1 sites;;
