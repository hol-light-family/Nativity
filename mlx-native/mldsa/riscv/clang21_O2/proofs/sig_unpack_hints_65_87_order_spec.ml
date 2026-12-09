(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_count_spec.ml";;

let mldsa_sig_unpack_hints_order mc (entry,finish) omega store_pc test_pc done_pc =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    (find ((=) mc o lhand o concl) (definitions())) (entry,finish) in
  let n = mk_small_numeral in
  let at = vsubst [n omega,`omega:num`; n store_pc,`storepc:num`;
    n test_pc,`testpc:num`; n done_pc,`donepc:num`;
    n (store_pc+24),`loopbranch:num`; n (test_pc+4),`firstbranch:num`;
    n (test_pc+8),`prevload:num`; n (test_pc+12),`orderbranch:num`;
    n (test_pc+16),`rejectpc:num`] in
  let order_test = prove
 (at `!pc e prev next start j (old:byte) (new:byte).
    start<j /\ j<omega ==>
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+testpc) /\ read S4 s = word start /\ read A1 s = word j /\
           read A2 s = prev /\ read A3 s = next /\
           read(memory :> bytes8 prev) s = old /\ read(memory :> bytes8 next) s = new /\
           read events s = e)
      (\s. read PC s = word(pc+(if val old<val new then storepc else rejectpc)) /\
           read A4 s = word_zx new /\
           read events s = APPEND
             [EventJump(word(pc+orderbranch),word(pc+(if val old<val new then storepc else rejectpc)),
                        (val old<val new));
              EventLoad(prev,1);EventJump(word(pc+firstbranch),word(pc+prevload),F);EventLoad(next,1)] e)
      (MAYCHANGE [PC;A4;A5] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC exec [1;2] THEN
  SUBGOAL_THEN `val(word start:int32)<val(word j:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `start<j /\ j<omega ==> start<4294967296 /\ j<4294967296`)];
    ALL_TAC] THEN
  MLDSA_SIGNING_BRANCH_TAC THEN RV32_IMAGE_STEPS_TAC exec [3;4] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND] THEN
  SIMP_TAC[VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV) in
  let index_store = prove
 (at `!pc e h prev next (v:byte) j stop x.
    j<stop /\ stop<=omega /\ aligned 4 h /\ nonoverlapping (h,1024) (word pc,libmldsa_size)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+storepc) /\ read S2 s = h /\ read S3 s = word stop /\
           read A0 s = word 1 /\ read A1 s = word j /\ read A2 s = prev /\
           read A3 s = next /\ read A4 s = word_zx v /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+(if j+1=stop then donepc else testpc)) /\
           read A0 s = word 1 /\ read A1 s = word(j+1) /\
           read A2 s = word_add prev (word 1) /\ read A3 s = word_add next (word 1) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
                 (if i=val v then word 1 else x i)) /\
           read events s = APPEND
             [EventJump(word(pc+loopbranch),word(pc+(if j+1=stop then donepc else testpc)),(j+1=stop));
              EventStore(word_add h (word(4*val v)),4)] e)
      (MAYCHANGE [PC;A1;A2;A3;A4] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes32(word_add h (word(4*val v)))])`,
  let offset = prove
   (`!v:byte. word_shl (word_zx v:int32) 2 = word(4*val v)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    SIMP_TAC[WORD_SHL_WORD;VAL_WORD_ZX;DIMINDEX_8;DIMINDEX_32;ARITH;MULT_SYM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `val(v:byte)<256` ASSUME_TAC THENL
   [MP_TAC(ISPEC `v:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8;ARITH];ALL_TAC] THEN
  SUBGOAL_THEN `aligned 4 (word_add h (word(4*val(v:byte))):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
  SUBGOAL_THEN `!i. i<256 /\ ~(i=val(v:byte)) ==>
                  read(memory :> bytes32(word_add h (word(4*i)))) s0 = (x:num->int32) i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[];ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec [1] THEN RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN
  RV32_IMAGE_STEPS_TAC exec (2--7) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[APPEND;GSYM WORD_ADD] THEN
  SUBGOAL_THEN `((word(j+1):int32) = word stop <=> j+1=stop) /\
                ((word stop:int32) = word(j+1) <=> j+1=stop)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `j<stop /\ stop<=omega ==> j+1<4294967296 /\ stop<4294967296`)] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]) in
  order_test,index_store;;

let MLDSA_SIG_UNPACK_HINTS_65_ORDER_TEST,MLDSA_SIG_UNPACK_HINTS_65_INDEX_STORE  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_order `rv32im_mldsa_multilevel_O2_hint_count_reject_65_mc:byte list`
    (layout_range "mldsa65_sig_unpack_hints") 55 0xc4c8 0xc4e4 0xc478);;

let MLDSA_SIG_UNPACK_HINTS_87_ORDER_TEST,MLDSA_SIG_UNPACK_HINTS_87_INDEX_STORE  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_order `rv32im_mldsa_multilevel_O2_hint_count_reject_87_mc:byte list`
    (layout_range "mldsa87_sig_unpack_hints") 75 0x1090c 0x10928 0x108b4);;
