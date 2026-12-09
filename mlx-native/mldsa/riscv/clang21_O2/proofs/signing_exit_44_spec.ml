(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_clear_44_spec.ml";;

let MLDSA_SIGN44_EXIT_EXEC = MLDSA_SIGNING_EXEC "signature_44_exit" (0xaa40,0xab54);;

(* Extend the existing restore-and-zero postcondition with the caller's
   signature. Exhaustion first clears the 2420-byte output. Success
   returns the candidate stored by the accepted attempt. *)
let mldsa_signing_exit_stmt clear entry sigbytes total =
  let at=vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral (entry-24),`errorpc:num`;
    mk_small_numeral sigbytes,`sigbytes:num`;mk_small_numeral total,`total:num`] in
  let external_args,outer = strip_forall clear in
  let external_call,rest = dest_imp outer in
  let addresses,inner = strip_forall rest in
  let layout,witness = dest_imp inner in
  let delta,run = dest_exists witness in
  let inputs,goal = strip_forall run in
  let pre,post,frame = match snd(strip_comb goal) with
    | [_;pre;post;frame] -> pre,post,frame
    | _ -> failwith "expected cleanup triple" in
  let s,pre = dest_abs pre and _,post = dest_abs post in
  let status = `if exhausted then word 0xfffffffc:int32 else word 0` in
  let pre = subst[at `word(pc+(if exhausted then errorpc else entry)):int32`,at `word(pc+entry):int32`] pre in
  let pre = list_mk_conj [pre;`read S1 s = sig`;at `read (memory :> bytes(sig,sigbytes)) s = candidate`] in
  let bounds = find_term (fun t -> type_of t = bool_ty && is_comb t &&
                          fst(strip_comb t) = `memaccess_inbounds: (32 address_uarch_event)list->
                            (int32#num)list->(int32#num)list->bool`) post in
  let f,args = strip_comb bounds in
  let region = at `sig:int32,sigbytes:num` in
  let add xs = mk_list(region::dest_list xs,type_of region) in
  let bounds' = list_mk_comb(f,[hd args;add(el 1 args);add(el 2 args)]) in
  let post = mk_conj(subst[bounds',bounds] post,
                     at `read (memory :> bytes(sig,sigbytes)) s = (if exhausted then 0 else candidate)`) in
  let frame' = vsubst[frame,`C:riscvstate->riscvstate->bool`]
                     (at `(C:riscvstate->riscvstate->bool) ,, MAYCHANGE [memory :> bytes(sig,sigbytes)]`) in
  let run = list_mk_comb(`ensures:(riscvstate->riscvstate->bool)->(riscvstate->bool)->
                           (riscvstate->bool)->(riscvstate->riscvstate->bool)->bool`,
                         [`riscv`;mk_abs(s,pre);mk_abs(s,post);frame']) in
  let layout' = mk_conj(layout,
    at `ALL (nonoverlapping (sig:int32,sigbytes)) [word_add (work:int32) (word 32),total;
       word_add (restore:int32) (word 1980),52;word pc,libmldsa_size;(ea:int32),el]`) in
  let inputs' = `candidate:num`::filter ((<>) `status:int32`) inputs in
  list_mk_forall(external_args,mk_imp(external_call,list_mk_forall(addresses @ [`sig:int32`;`exhausted:bool`],
    mk_imp(layout',mk_exists(delta,list_mk_forall(inputs',vsubst[status,`status:int32`] run))))));;

let MLDSA_SIGN44_EXIT_STMT = mldsa_signing_exit_stmt MLDSA_SIGN44_CLEAR_STMT 0xaa58 2420 28928;;

let mldsa_signing_exit_path_tac exec entry sigbytes wipes finish exhausted =
  ASM_REWRITE_TAC[] THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
  (if exhausted then
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN
    RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 6 THEN
    MLDSA_SIGNING_CALL_TAC exec "fill"
      [`read events s`;`pc:num`;`sig:int32`;`word 0:int32`;mk_icomb(`word:num->int32`,mk_small_numeral sigbytes);`read RA s`] 7 THEN
    SUBGOAL_THEN (vsubst[mk_small_numeral sigbytes,`sigbytes:num`] `read(memory :> bytes(sig,sigbytes)) s7 = 0`) ASSUME_TAC THENL
     [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
  (let n = if exhausted then 7 else 0 in
    let rec clear first count = function
      | [] -> RV32_IMAGE_STEPS_TAC exec (first--(n+count+1+(finish-entry)/4))
      | (site,offset,size)::rest ->
          let jump=n+count+1+(site-entry)/4 in
          MLDSA_SIGN44_ZERO_CALL_TAC exec first jump offset size THEN
          clear (jump+2) (count+1) rest in
    clear (n+1) 0 wipes) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
  (CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_signing_exit stmt exec entry sigbytes wipes finish =
  let path=mldsa_signing_exit_path_tac exec entry sigbytes wipes finish in
  prove (stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let call = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN (fst(dest_exists(concl call))) (LABEL_TAC "fill") call) THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`work:int32`;`restore:int32`;`ra:int32`;`sig:int32`;`exhausted:bool`] THEN
  REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN ASM_CASES_TAC `exhausted:bool` THENL
   [W(fun g -> ACCEPT_TAC(TAC_PROOF(g,path true)));
    W(fun g -> ACCEPT_TAC(TAC_PROOF(g,path false)))]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXIT_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_signing_exit MLDSA_SIGN44_EXIT_STMT MLDSA_SIGN44_EXIT_EXEC 0xaa58 2420
    [0xaa6c,32,4096;0xaa94,4128,4096;0xaabc,8224,4096;0xaae4,12320,16384;0xab0c,28704,256] 0xab50);;
