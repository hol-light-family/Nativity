(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_clear_spec.ml";;

(* Preserve the twelve incoming saved registers in the slots consumed
   by the epilogue. Level 87 keeps pk in the local stack frame. *)
let mldsa_rv32_keypair_enter level entry exit lower =
  let n=mk_small_numeral and s=`s:riscvstate` and spill=level=87 in
  let js=0--11 and restore=`restore:int32` and work=`work:int32` in
  let reg j=mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`) in
  let f j=mk_comb(`saved:num->int32`,n j) in
  let before=map(fun j->mk_eq(list_mk_icomb "read" [reg j;s],f j))js in
  let after=map(fun j->vsubst[n(2024-4*j),`off:num`;f j,`x:int32`] `read(memory :> bytes32(word_add restore (word off))) s=x`)js in
  let savedpk=if spill then `read(memory :> bytes32(word_add work (word 28))) s=pk:int32` else `read S2 s=pk:int32` in
  let buf=`word_add restore (word 1980):int32` and slot=`word_add work (word 28):int32` in
  let regions=mk_list((if spill then [`memory :> bytes(word_add work (word 28),4)`] else [])@[`memory :> bytes(word_add restore (word 1980),52)`],
    `:(riscvstate,num)component`) in
  let pairs=mk_list((if spill then [mk_pair(slot,`4`)] else [])@[mk_pair(buf,`52`)],`:int32#num`) in
  let writes=map(fun j->vsubst[n(1980+4*j),`off:num`] `EventStore(word_add restore (word off):int32,4)`)(0--12) in
  let evs=mk_list((if spill then [`EventStore(word_add work (word 28):int32,4)`] else [])@writes,`:32 address_uarch_event`) in
  let stmt=vsubst[n entry,`entry:num`;n exit,`exit:num`;n lower,`lower:num`;mk_abs(s,list_mk_conj before),`initial:riscvstate->bool`;
    mk_abs(s,list_mk_conj(savedpk::after)),`saved_state:riscvstate->bool`;regions,`writes:((riscvstate,num)component)list`;
    pairs,`ranges:(int32#num)list`;evs,`delta:(32 address_uarch_event)list`;
    (if spill then `nonoverlapping (word_add (work:int32) (word 28),4) (word_add restore (word 1980),52)` else `T`),`spill_layout:bool`]
    `aligned 4 (word pc:int32) /\ aligned 4 restore /\ aligned 16 work /\
     word_and (word_sub restore (word lower)) (word 4294967264)=work /\ spill_layout /\
     ALL (nonoverlapping (word pc,libmldsa_size)) (ranges:(int32#num)list) ==>
     ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+entry) /\ read SP s=word_add restore (word 2032) /\ read RA s=ra /\ C_ARGUMENTS [pk;sk;coins] s /\ initial s /\ read events s=e)
      (\s. read PC s=word(pc+exit) /\ read SP s=work /\ read S0 s=word_add restore (word 2032) /\ read S1 s=sk /\ read A2 s=coins /\
           saved_state s /\ read(memory :> bytes32(word_add restore (word 2028))) s=ra /\ read events s=APPEND delta e)
      (MAYCHANGE [PC;SP;S0;S1;S2;A3] ,, MAYCHANGE [events] ,, MAYCHANGE (writes:((riscvstate,num)component)list))` in
  let vars=[`e:(32 address_uarch_event)list`;`pc:num`;restore;work;`pk:int32`;`sk:int32`;`coins:int32`;`ra:int32`;`saved:num->int32`] in
  let ()=if frees(list_mk_forall(vars,stmt))<>[] || type_vars_in_term stmt<>[] then failwith "open keypair entry" in
  let rule=MLDSA_SIGNING_EXEC ("keypair_enter_"^string_of_int level) (entry,exit) in
  let offset=prove(vsubst[n(4294967296-lower),`neg:num`;n lower,`n:num`]
    `word_add restore (word neg):int32=word_sub restore (word n)`,
    BITBLAST_TAC) in
  let workeq=ASSUME(vsubst[n lower,`n:num`] `word_and (word_sub restore (word n):int32) (word 4294967264)=work`) in
  let eq=if spill then REFL `word_sub restore (word 5488):int32` else
    WORD_RULE(vsubst[n(lower-2048),`second:num`;n lower,`lower:num`]
      `word_sub (word_sub restore (word 2048)) (word second):int32=word_sub restore (word lower)`) in
  prove(list_mk_forall(vars,stmt),REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC rule (1--((exit-entry)/4-1)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[eq;offset;workeq]) THEN RV32_IMAGE_STEPS_TAC rule [(exit-entry)/4] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;eq;offset] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[eq;offset]);;

let MLDSA44_KEYPAIR_ENTER = assuming_proofs (fun () ->
  mldsa_rv32_keypair_enter 44 (layout "mldsa44_keypair_internal") 0x97c8 2416);;

let MLDSA65_KEYPAIR_ENTER = assuming_proofs (fun () ->
  mldsa_rv32_keypair_enter 65 (layout "mldsa65_keypair_internal") 0xe0fc 3440);;

let MLDSA87_KEYPAIR_ENTER = assuming_proofs (fun () ->
  mldsa_rv32_keypair_enter 87 (layout "mldsa87_keypair_internal") 0x129b8 5488);;
