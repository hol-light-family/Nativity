(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/dec_compare_spec.ml";;

(* Clang copies z in eight little-endian words and saves the ciphertext
   comparison mask before reusing its two registers for the first word. *)

let dec_copy_z_events off boff =
  let events evt base offsets =
    map(fun i -> vsubst[mk_small_numeral(base+i),`i:num`] evt) (rev offsets) in
  mk_list(events `EventStore(word_add sp (word i):int32,4)` boff [0;4;8;12;16;20;24;28] @
                   events `EventLoad(word_add p (word i):int32,1)` off ((0--27) @ [29;28;30;31]),
                   `:32 address_uarch_event`);;

let DEC_COPY_Z_RULE k =
  let start = el(k-2) [0x9d40;0xd08c;0x4a84] in
  let boff = if k=2 then 0 else 32 and off = el(k-2) [1600;321;1089] in
  let at = vsubst [mk_small_numeral start,`first:num`;mk_small_numeral(start+356),`finish:num`;
                   mk_small_numeral off,`off:num`;mk_small_numeral boff,`buf:num`;
                   (if k=2 then `S3` else `S6`),mk_var("zreg",type_of `A0`);
                   (if k=2 then `S5` else `S4`),mk_var("maskreg",type_of `A0`)] in
  let es = dec_copy_z_events off boff in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`p:int32`;`z:int256`;
                             `x:int32`;`y:int32`;`pc:num`],at(vsubst [es,`es:(32 address_uarch_event)list`]
    `aligned 4 sp /\ nonoverlapping (word_add sp (word buf),32) (word pc,libmlkem_size) ==>
      ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
             read PC s = word(pc+first) /\ read SP s = sp /\ read zreg s = p /\
             read A0 s = x /\ read A1 s = y /\ read(memory :> bytes256(word_add p (word off))) s = z /\
             read events s = e)
        (\s. read PC s = word(pc+finish) /\ read maskreg s = word_xor y x /\
             read(memory :> bytes256(word_add sp (word buf))) s = z /\
             read events s = APPEND es e /\
             memaccess_inbounds es [word_add p (word off),32] [word_add sp (word buf),32])
        (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6;zreg;maskreg;S5;S6;S7;S8;S9;S10;S11] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word buf),32)])`)) in
  let norm = [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] in
  prove(stmt,
    REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
      REWRITE_RULE norm o CONV_RULE(READ_MEMORY_SPLIT_CONV 5) o
      check(fun th -> concl th = at `read(memory :> bytes256(word_add p (word off))) s0 = z`)) THEN
    RV32_IMAGE_STEPS_TAC (rv32_dec_exec k) (1--89) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC norm THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND] THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLKEM512_DEC_COPY_Z = assuming_proofs (fun () -> DEC_COPY_Z_RULE 2);;
let MLKEM768_DEC_COPY_Z = assuming_proofs (fun () -> DEC_COPY_Z_RULE 3);;
let MLKEM1024_DEC_COPY_Z = assuming_proofs (fun () -> DEC_COPY_Z_RULE 4);;
