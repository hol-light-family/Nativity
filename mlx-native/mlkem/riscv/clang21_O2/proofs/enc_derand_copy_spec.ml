(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_compare_spec.ml";;

(* Clang assembles eight little-endian words in registers before any store.
   Split the ghost input into bytes for the loads and words for the stores. *)

let enc_copy_trace src dst =
  let addr base n = if n = 0 then base else
    vsubst [base,`p:int32`;mk_small_numeral n,`off:num`] `word_add p (word off):int32` in
  let events constr base offsets = map (fun i -> vsubst
    [addr base i,`p:int32`] constr) (rev offsets) in
  let loads = [28;29;30;31;24;25;26;27;20;21;22;23;16;17;18;19;
               12;13;14;15;8;9;10;11;4;5;6;7;1;0;2;3] in
  let stores = [16;20;24;28;0;4;8;12] in
  mk_list(events `EventStore(p:int32,4)` dst stores @
          events `EventLoad(p:int32,1)` src loads,`:32 address_uarch_event`);;

let ENC_DERAND_COPY_RULE exec first voff =
  let at = vsubst [mk_small_numeral first,`first:num`; mk_small_numeral(first+352),`last:num`;
                   mk_small_numeral voff,`voff:num`] in
  let dst = at `word_add sp (word voff):int32` in
  let trace = enc_copy_trace `coins:int32` dst in
  let stmt = at(vsubst [trace,`es:(32 address_uarch_event)list`]
    `aligned 4 sp /\ nonoverlapping (word_add sp (word voff),32) (word pc,libmlkem_size)
       ==> ensures riscv
          (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
               read PC s = word(pc+first) /\ read SP s = sp /\ read S4 s = coins /\
               read (memory :> bytes256 coins) s = m /\ read events s = e)
          (\s. read PC s = word(pc+last) /\ read (memory :> bytes256 (word_add sp (word voff))) s = m /\
               read events s = APPEND es e /\
               memaccess_inbounds es [coins,32] [word_add sp (word voff),32])
          (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6; A7; T0; T1; T2; T3; T4; T5; T6;
                      S4; S5; S6; S7; S8; S9] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add sp (word voff),32)])`) in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`coins:int32`;`m:int256`;`pc:num`],stmt) in
  prove(stmt,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE (READ_MEMORY_SPLIT_CONV 5) o
      check (fun th -> concl th = `read(memory :> bytes256 coins) s0 = m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--88) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC (READ_MEMORY_SPLIT_CONV 3) THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let ENC_DERAND_K2_COPY = assuming_proofs (fun () -> ENC_DERAND_COPY_RULE ENC_DERAND_K2_EXEC 0x9854 800);;
let ENC_DERAND_K3_COPY = assuming_proofs (fun () -> ENC_DERAND_COPY_RULE ENC_DERAND_K3_EXEC 0xcb9c 1184);;
let ENC_DERAND_K4_COPY = assuming_proofs (fun () -> ENC_DERAND_COPY_RULE ENC_DERAND_K4_EXEC 0x4594 1568);;
