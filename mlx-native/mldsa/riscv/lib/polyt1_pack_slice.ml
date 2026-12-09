(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/polyt_pack_steps.ml";;

(* Pinned mldsa_polyt1_pack bytes. Each image lift checks its slice. *)
let rv32_mldsa_polyt1_pack_mc = define_word_list "rv32_mldsa_polyt1_pack_mc"
  (term_of_bytes (Bytes.of_string "\x13\x86\x85\x00\x13\x05\x25\x00\x93\x85\x85\x40\x83\x26\x86\xff\
    \x23\x0f\xd5\xfe\x83\x26\x86\xff\x03\x27\xc6\xff\x93\xd6\x86\x00\
    \x13\x17\x27\x00\xb3\x66\xd7\x00\xa3\x0f\xd5\xfe\x83\x26\xc6\xff\
    \x03\x27\x06\x00\x93\xd6\x66\x00\x13\x17\x47\x00\xb3\x66\xd7\x00\
    \x23\x00\xd5\x00\x83\x26\x06\x00\x03\x27\x46\x00\x93\xd6\x46\x00\
    \x13\x17\x67\x00\xb3\x66\xd7\x00\xa3\x00\xd5\x00\x83\x26\x46\x00\
    \x13\x06\x06\x01\x93\xd6\x26\x00\x23\x01\xd5\x00\x13\x05\x55\x00\
    \xe3\x1e\xb6\xf8\x67\x80\x00\x00"));;

let mldsa_rv32_polyt1_slice_iter = new_definition
 `mldsa_rv32_polyt1_slice_iter (d:int32) a pc i =
    let r = \j. EventLoad(word_add a (word(4*(4*i+j))),4) in
    let w = \j. EventStore(word_add d (word(5*i+j)),1) in
    [EventJump(word(pc+0x70),word(if i+1<64 then pc+0xc else pc+0x74),(i+1<64));
     w 4;r 3;w 3;r 3;r 2;w 2;r 2;r 1;w 1;r 1;r 0;w 0;r 0]`;;

let MLDSA_POLYT1_TRACE_BOUND = prove
 (`!n d a pc. n<=64 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_polyt1_slice_iter d a pc)) [a,1024;d,320] [d,320]`,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_rv32_polyt1_slice_iter;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_POLYT1_PACK_SLICE =
  let exec = RISCV_MK_EXEC_RULE rv32_mldsa_polyt1_pack_mc in
  let input=mldsa_rv32_pack_offsets `a:int32` 4 4 8 and output=mldsa_rv32_pack_offsets `d:int32` 5 1 2 in
  let scaled=map(fun n->REWRITE_RULE[ADD_CLAUSES](ARITH_RULE(vsubst[mk_small_numeral n,`j:num`;mk_small_numeral(4*n),`m:num`]
    `16*i+m=4*(4*i+j)`)))(0--3) in
  let addrs=input@output@scaled and split,divmod=mldsa_rv32_pack_indices 5 in
  let branch=prove(`!a:int32 i. i<64 ==>
    (~(word_add (word_add a (word(16*i+8))) (word 16)=word_add a (word 1032)) <=> i+1<64)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<64 ==> (16*i+8)+16<4294967296`] THEN ASM_ARITH_TAC) in
  let reads j=let k=mk_small_numeral j in
    SPECL[mk_binop `(+):num->num->num` `4*i` k] in
  prove
   (`!e d a x pc stackpointer ra. aligned 4 (word pc:int32) /\ aligned 4 a /\ aligned 4 ra /\
      nonoverlapping (d,320) (a,1024) /\ nonoverlapping (d,320) (word pc,120) ==>
     ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32_mldsa_polyt1_pack_mc /\
           read PC s=word(pc) /\ read RA s=ra /\ read SP s=stackpointer /\ C_ARGUMENTS [d;a] s /\ read events s=e /\
           (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j))
      (\s. read PC s=ra /\ read SP s=stackpointer /\
           (!j. j<320 ==> read(memory :> bytes8(word_add d (word j))) s=mld_polyt1_pack x j) /\
           read events s=CONS (EventJump(word(pc+0x74),ra,T)) (APPEND (ENUMERATEL 64 (mldsa_rv32_polyt1_slice_iter d a pc)) e))
      (MAYCHANGE [PC;A0;A1;A2;A3;A4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,320)])`,
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `64` `pc+0xc` `pc+0x74`
     `\i s. read SP s=stackpointer /\ read RA s=ra /\ read A0 s=word_add d (word(5*i+2)) /\
           read A2 s=word_add a (word(16*i+8)) /\ read A1 s=word_add a (word 1032) /\
           (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j) /\
           (!j. j<5*i ==> read(memory :> bytes8(word_add d (word j))) s=mld_polyt1_pack x j) /\
           read events s=APPEND (ENUMERATEL i (mldsa_rv32_polyt1_slice_iter d a pc)) e` THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned 4 (word_add a (word(16*i+8)):int32)` ASSUME_TAC THENL
       [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
      MAP_EVERY(fun j->let k=mk_small_numeral j in FIRST_ASSUM(fun th->let th=reads j th in
        let t=MP th (MATCH_MP (ARITH_RULE(vsubst[k,`j:num`] `i<64 ==> 4*i+j<256`)) (ASSUME `i<64`)) in
        let v=REWRITE_RULE[ADD_CLAUSES] t in
        MAP_EVERY ASSUME_TAC (v::map(fun th->ONCE_REWRITE_RULE[GSYM th] v)(el j scaled::input))))(0--3) THEN
      RV32_IMAGE_STEPS_TAC exec (1--26) THEN RULE_ASSUM_TAC(REWRITE_RULE(addrs@[ADD_CLAUSES])) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `4*(4*i+2)=16*i+8`] THEN
      ASM_SIMP_TAC[branch] THEN REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_polyt1_slice_iter;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC;ADD_CLAUSES;
          ARITH_RULE `4*(4*i+2)=16*i+8`] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[split] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[mld_polyt1_pack] THEN SIMP_TAC[divmod;ARITH] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      REPEAT CONJ_TAC THEN MLDSA_POLYT_PACK_BYTE_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND]]);;

let MLDSA_POLYT1_PACK_SLICE_FULL =
  mldsa_polyt_pack_slice_full MLDSA_POLYT1_PACK_SLICE
    MLDSA_POLYT1_TRACE_BOUND 0 320 64;;
