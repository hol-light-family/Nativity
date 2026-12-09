(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_tables_spec.ml";;

needs "lib/riscv/calls.ml";;

(* The bounds checks at entry establish 0 <= id <= 12. Each indexed
   32-bit jump-table entry is relative to the indexed table.
   The return value below is the first PC of its digest-length case. *)
let mldsa_prefix_dispatch exec entry table jumps h offset =
  let wrap tm =
    let k = rand(rand tm) in
    if not (is_numeral k) || dest_numeral k </ num 4294967296
    then failwith "prefix offset" else
    (REWR_CONV WORD_ADD THENC RAND_CONV WORD_REDUCE_CONV THENC REWR_CONV (GSYM WORD_ADD)) tm in
  let target = entry + offset in
  let slot = List.nth jumps h in
  let imm = rhs(rand(concl(SPEC_ALL slot))) in
  let n = mk_small_numeral in
  let target_pc = vsubst [n target,`target:num`] `word(pc+target):int32` in
  prove
   (vsubst [n h,`h:num`; n (4*h),`scaled:num`; n (table + 4*h),`slot:num`;
            n (entry+0x38),`dispatch:num`; n (entry+0x50),`jump:num`;
            n target,`target:num`; imm,`disp:int32`]
    `!pc e. aligned 4 (word pc:int32)
     ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+dispatch) /\ read A5 s = word h /\
           read (memory :> bytes32 (word(pc+slot))) s = disp /\ read events s = e)
      (\s. read PC s = word(pc+target) /\ read S0 s = word scaled /\
           read events s = APPEND
             [EventJump(word(pc+jump),word(pc+target),T);
              EventLoad(word(pc+slot),4)] e)
      (MAYCHANGE [PC; S0; A6; A7] ,, MAYCHANGE [events])`,
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN
    RULE_ASSUM_TAC(CONV_RULE (DEPTH_CONV WORD_NUM_RED_CONV) o
      REWRITE_RULE[WORD_ADD_0; GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE (ONCE_DEPTH_CONV RV32_OFFSET_CONV)) THEN
    RULE_ASSUM_TAC(CONV_RULE (DEPTH_CONV wrap)) THEN
    RV32_IMAGE_STEPS_TAC exec [5;6] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]) THEN
    RULE_ASSUM_TAC(CONV_RULE (DEPTH_CONV wrap)) THEN
    RV32_JALR_STEP_TAC exec target_pc 7 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND] THEN
    CONV_TAC WORD_RULE);;

let mldsa_prefix_dispatch_cases exec entry table jumps =
  List.mapi (mldsa_prefix_dispatch exec entry table jumps)
    [0x5c;0x118;0x54;0x14c;0x108;0x118;0x54;0x118;0x54;0x14c;0x108;0x54;0x108];;
