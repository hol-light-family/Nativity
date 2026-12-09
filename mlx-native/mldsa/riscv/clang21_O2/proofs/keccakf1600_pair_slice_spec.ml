(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/keccakf1600_permute.ml";;
needs "lib/riscv/relative.ml";;
needs "common/keccak_spec.ml";;
needs "riscv/proofs/consttime.ml";;

(* Decode the two rounds relative to the first byte of the shared slice. *)
let rv32_keccak_pair_slice =
  `SUB_LIST (412,5408) rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_permute_mc`;;

let RV32_KECCAK_PAIR_EXEC =
  let mc = rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_permute_mc in
  let bytes = (RAND_CONV(REWR_CONV mc) THENC SUB_LIST_CONV) rv32_keccak_pair_slice in
  RISCV_MK_EXEC_RULE bytes;;

(* At the loop header and at the exit test each lane occupies two
   32-bit components, low half first. Spill offsets are relative to the
   adjusted SP. The pair body only writes the low 236 bytes of the frame. *)
let rv32_keccak_pair_components =
  let spill n = vsubst [mk_small_numeral n,`offset:num`]
                       `memory :> bytes32(word_add sp (word offset))` in
  [spill 220; spill 228; spill 224; spill 196; `S10`; spill 204;
   spill 200; spill 208; spill 216; spill 212; spill 168; spill 180;
   spill 148; spill 128; spill 144; spill 184; spill 188; spill 140;
   `S2`; spill 192; spill 156; spill 160; spill 120; `T4`;
   spill 108; spill 164; spill 152; spill 172; spill 176; spill 136;
   `S1`; `T0`; `T1`; spill 132; `S4`; spill 112;
   `S9`; spill 116; spill 124; `T6`; spill 104; `T3`;
   `A4`; `S6`; `S11`; `T5`; spill 100; `S5`;
   `A6`; `A3`];;

let rv32_keccak_half lane n =
  list_mk_comb(`word_subword:int64->num#num->int32`,
               [lane; mk_pair(mk_small_numeral(32 * n),`32`)]);;

let rv32_keccak_lanes_at state lanes =
  let halves = flat (map (fun l -> [rv32_keccak_half l 0; rv32_keccak_half l 1]) lanes) in
  list_mk_conj (map2 (fun c v -> mk_eq(list_mk_icomb "read" [c;state],v))
                     rv32_keccak_pair_components halves);;

let rv32_keccak_pair_lanes =
  let a = `A:int64 list` and s = `s:riscvstate` and sp = `sp:int32` in
  let lanes = map (fun j -> list_mk_comb(`EL:num->int64 list->int64`,[mk_small_numeral j;a])) (0--24) in
  new_definition (list_mk_forall([sp;a;s],mk_eq
    (list_mk_comb(`rv32_keccak_pair_lanes:int32->int64 list->riscvstate->bool`,[sp;a;s]),
     rv32_keccak_lanes_at s lanes)));;

let rv32_keccak_pair_trace =
  let access off =
    let th = option_get((snd RV32_KECCAK_PAIR_EXEC).(off)) in
    match strip_comb(rand(rand(snd(strip_forall(concl th))))) with
    | Const(op,_),[_;base;imm] when op="riscv_LW" || op="riscv_SW" ->
        let ptr = if base = `SP` then `sp:int32` else if base = `T4` then `rc:int32`
                  else failwith "unexpected Keccak memory base" in
        let addr = list_mk_icomb "word_add" [ptr;imm] in
        Some(mk_comb((if op="riscv_LW" then `EventLoad:int32#num->32 address_uarch_event`
                      else `EventStore:int32#num->32 address_uarch_event`),mk_pair(addr,`4`)))
    | _ -> None in
  let trace = List.filter_map (fun i -> access (4*i)) (rev(0--1351)) in
  new_definition(mk_eq(`rv32_keccak_pair_trace (sp:int32) (rc:int32):(32 address_uarch_event)list`,
                       mk_list(trace,`:32 address_uarch_event`)));;

let rv32_keccak_pair_statement code code_base entry exit_pc code_region =
  list_mk_forall
   ([`e:(32 address_uarch_event)list`; `pc:num`; `sp:int32`; `rc:int32`; `table:int32`;
     `rc0:int64`; `rc1:int64`; `A:int64 list`],
    vsubst [code,`code:byte list`; code_base,`code_base:int32`; entry,`entry:int32`;
            exit_pc,`exit_pc:int32`; code_region,`code_region:int32#num`]
   `LENGTH A = 25 /\ aligned 4 sp /\ aligned 4 rc /\
    nonoverlapping (sp,236) code_region /\
    nonoverlapping (sp,236) (word_sub rc (word 8),16)
    ==> ensures riscv
        (\s. aligned_bytes_loaded s code_base code /\
             read PC s = entry /\ read SP s = sp /\
             read (memory :> bytes32(word_add sp (word 232))) s = rc /\
             read (memory :> bytes32(word_add sp (word 12))) s = table /\
             read (memory :> bytes32(word_sub rc (word 8))) s = word_subword rc0 (0,32) /\
             read (memory :> bytes32(word_sub rc (word 4))) s = word_subword rc0 (32,32) /\
             read (memory :> bytes32 rc) s = word_subword rc1 (0,32) /\
             read (memory :> bytes32(word_add rc (word 4))) s = word_subword rc1 (32,32) /\
             rv32_keccak_pair_lanes sp A s /\ read events s = e)
        (\s. read PC s = exit_pc /\
             read A1 s = word_add rc (word 16) /\ read A0 s = word_add table (word 200) /\
             read (memory :> bytes32(word_add sp (word 232))) s = word_add rc (word 16) /\
             rv32_keccak_pair_lanes sp (keccak_round rc1 (keccak_round rc0 A)) s /\
             read events s = APPEND (rv32_keccak_pair_trace sp rc) e)
        (MAYCHANGE [PC; RA; A0; A1; A2; A3; A4; A5; A6; A7;
                    T0; T1; T2; T3; T4; T5; T6; S0; S1; S2; S3; S4; S5;
                    S6; S7; S8; S9; S10; S11] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(word_add sp (word 16),220)])`);;

let RV32_KECCAK_PAIR_SLICE_STMT =
  rv32_keccak_pair_statement rv32_keccak_pair_slice `word pc:int32`
    `word pc:int32` `word(pc+5408):int32` `word pc:int32,5408`;;

let RV32_KECCAK_PAIR_SLICE = assume_spec RV32_KECCAK_PAIR_SLICE_STMT;;

let RV32_KECCAK_PAIR_INBOUNDS = prove
 (`!a sp tab:int32 i. i<12 ==>
     memaccess_inbounds (rv32_keccak_pair_trace sp (word_add tab (word(16*i+8))))
       [a,200;sp,288;tab,192] [a,200;sp,288]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rv32_keccak_pair_trace;
    WORD_RULE `word_add tab (word(16*i+8)):int32 = word_add (word_add tab (word(16*i))) (word 8)`;
    GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  REWRITE_TAC[WORD_RULE `word(16*i+8):int32 = word_add (word(16*i)) (word 8)`;
              GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD] THEN CONTAINED_TAC);;
