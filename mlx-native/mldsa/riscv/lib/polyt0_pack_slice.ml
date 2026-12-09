(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/polyt_pack_steps.ml";;

(* Pinned mldsa_polyt0_pack bytes. Each image lift checks its slice. *)
let rv32_mldsa_polyt0_pack_mc = define_word_list "rv32_mldsa_polyt0_pack_mc"
  (term_of_bytes (Bytes.of_string "\x13\x01\x01\xfd\x23\x26\x81\x02\x23\x24\x91\x02\x23\x22\x21\x03\
    \x13\x86\x05\x01\x13\x05\x65\x00\x93\x85\x05\x41\xb7\x16\x00\x00\
    \x03\x27\x06\xff\x83\x27\x46\xff\x03\x28\x86\xff\x83\x28\xc6\xff\
    \x83\x22\x06\x00\x03\x23\x46\x00\x83\x23\x86\x00\x03\x2e\xc6\x00\
    \x33\x87\xe6\x40\xb3\x87\xf6\x40\x33\x88\x06\x41\xb3\x88\x16\x41\
    \xb3\x82\x56\x40\x33\x83\x66\x40\xb3\x83\x76\x40\x33\x8e\xc6\x41\
    \x93\x5e\x87\x00\x13\x9f\x57\x00\x93\xdf\xb7\x00\x13\x14\x28\x00\
    \x13\x58\x68\x00\x93\x94\x78\x00\x13\xd9\x98\x00\xb3\x6e\xdf\x01\
    \x13\x9f\x42\x00\xb3\x6f\xf4\x01\x13\xd4\xc2\x00\x33\xe8\x04\x01\
    \x93\x14\x13\x00\x13\x53\x73\x00\x33\x6f\x2f\x01\x13\x99\x63\x00\
    \x33\xe4\x84\x00\x93\xd4\xa3\x00\x33\x63\x69\x00\x13\x19\x3e\x00\
    \xb3\x64\x99\x00\x13\x5e\x5e\x00\x23\x03\xc5\x01\x13\x06\x06\x02\
    \x93\xd7\x37\x00\x93\xd8\x18\x00\x93\xd2\x42\x00\x93\xd3\x23\x00\
    \x23\x0d\xe5\xfe\xa3\x0d\xd5\xff\x23\x0e\xf5\xfe\xa3\x0e\xf5\xff\
    \x23\x0f\x05\xff\xa3\x0f\x15\xff\x23\x00\xe5\x01\xa3\x00\x55\x00\
    \x23\x01\x85\x00\xa3\x01\x65\x00\x23\x02\x75\x00\xa3\x02\x95\x00\
    \x13\x05\xd5\x00\xe3\x1e\xb6\xf0\x23\x2a\x01\x00\x23\x2c\x01\x00\
    \x23\x2e\x01\x00\x23\x20\x01\x02\x23\x22\x01\x00\x23\x24\x01\x00\
    \x23\x26\x01\x00\x23\x28\x01\x00\x13\x05\x41\x00\x03\x24\xc1\x02\
    \x83\x24\x81\x02\x03\x29\x41\x02\x13\x01\x01\x03\x67\x80\x00\x00"));;

let mldsa_rv32_polyt0_slice_iter = new_definition
 `mldsa_rv32_polyt0_slice_iter (d:int32) a pc i =
    let r = \j. EventLoad(word_add a (word(4*(8*i+j))),4) in
    let w = \j. EventStore(word_add d (word(13*i+j)),1) in
    [EventJump(word(pc+0x104),word(if i+1<32 then pc+0x20 else pc+0x108),(i+1<32));
     w 11;w 10;w 9;w 8;w 7;w 6;w 5;w 4;w 3;w 2;w 1;w 0;w 12;r 7;r 6;r 5;r 4;r 3;r 2;r 1;r 0]`;;

let MLDSA_POLYT0_TRACE_BOUND = prove
 (`!n d a pc. n<=32 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_polyt0_slice_iter d a pc)) [a,1024;d,416] [d,416]`,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[mldsa_rv32_polyt0_slice_iter;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_POLYT0_PACK_SLICE =
  let exec = RISCV_MK_EXEC_RULE rv32_mldsa_polyt0_pack_mc in
  let input=mldsa_rv32_pack_offsets `a:int32` 8 4 16 and output=mldsa_rv32_pack_offsets `d:int32` 13 1 6 in
  let scaled=map(fun n->REWRITE_RULE[ADD_CLAUSES](ARITH_RULE(vsubst[mk_small_numeral n,`j:num`;mk_small_numeral(4*n),`m:num`]
    `32*i+m=4*(8*i+j)`)))(0--7) in
  let addrs=input@output@scaled and split,divmod=mldsa_rv32_pack_indices 13 in
  let branch=prove(`!a:int32 i. i<32 ==>
    (~(word_add (word_add a (word(32*i+16))) (word 32)=word_add a (word 1040)) <=> i+1<32)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<32 ==> (32*i+16)+32<4294967296`] THEN ASM_ARITH_TAC) in
  let reads j=let k=mk_small_numeral j in
    SPECL[mk_binop `(+):num->num->num` `8*i` k] in
  prove
   (`!e d a x pc stackpointer ra. aligned 4 (word pc:int32) /\ aligned 4 a /\ aligned 4 stackpointer /\ aligned 4 ra /\
      nonoverlapping (word_sub stackpointer (word 48),48) (d,416) /\
      ALLPAIRS nonoverlapping [word_sub stackpointer (word 48),48;d,416] [a,1024;word pc,320] ==>
     ensures riscv
      (\s. aligned_bytes_loaded s (word pc) rv32_mldsa_polyt0_pack_mc /\
           read PC s=word(pc) /\ read RA s=ra /\ read SP s=stackpointer /\ C_ARGUMENTS [d;a] s /\ read events s=e /\
           (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j))
      (\s. read PC s=ra /\ read SP s=stackpointer /\
           (!j. j<416 ==> read(memory :> bytes8(word_add d (word j))) s=mld_polyt0_pack x j) /\
           read events s=let sp=word_sub stackpointer (word 48):int32 in
             APPEND (CONS (EventJump(word(pc+0x13c),ra,T))
               (APPEND (MAP (\j. EventLoad(word_add sp (word j),4)) [36;40;44])
                       (MAP (\j. EventStore(word_add sp (word j),4)) [16;12;8;4;32;28;24;20])))
               (APPEND (ENUMERATEL 32 (mldsa_rv32_polyt0_slice_iter d a pc))
                 (APPEND (MAP (\j. EventStore(word_add sp (word j),4)) [36;40;44]) e)))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,416);memory :> bytes(word_sub stackpointer (word 48),48)])`,
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`x:num->int32`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI;
      WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32=sp`] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (uncurry ENSURES_PRESERVED_TAC) ["r0",`S0`;"r1",`S1`;"r2",`S2`] THEN
    ENSURES_WHILE_UP2_TAC `32` `pc+0x20` `pc+0x108`
     `\i s. read SP s=sp /\ read RA s=ra /\ read A0 s=word_add d (word(13*i+6)) /\
           read A2 s=word_add a (word(32*i+16)) /\ read A1 s=word_add a (word 1040) /\
           read A3 s=word 4096 /\ read(memory :> bytes32(word_add sp (word 44))) s=r0 /\
           read(memory :> bytes32(word_add sp (word 40))) s=r1 /\ read(memory :> bytes32(word_add sp (word 36))) s=r2 /\
           (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s=x j) /\
           (!j. j<13*i ==> read(memory :> bytes8(word_add d (word j))) s=mld_polyt0_pack x j) /\
           read events s=APPEND (ENUMERATEL i (mldsa_rv32_polyt0_slice_iter d a pc))
             (APPEND (MAP (\j. EventStore(word_add sp (word j),4)) [36;40;44]) e)` THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;MAP;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned 4 (word_add a (word(32*i+16)):int32)` ASSUME_TAC THENL
       [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
      MAP_EVERY(fun j->let k=mk_small_numeral j in FIRST_ASSUM(fun th->let th=reads j th in
        let t=MP th (MATCH_MP (ARITH_RULE(vsubst[k,`j:num`] `i<32 ==> 8*i+j<256`)) (ASSUME `i<32`)) in
        let v=REWRITE_RULE[ADD_CLAUSES] t in
        MAP_EVERY ASSUME_TAC (v::map(fun th->ONCE_REWRITE_RULE[GSYM th] v)(el j scaled::input))))(0--7) THEN
      RV32_IMAGE_STEPS_TAC exec (1--58) THEN RULE_ASSUM_TAC(REWRITE_RULE(addrs@[ADD_CLAUSES])) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `4*(8*i+4)=32*i+16`] THEN
      ASM_SIMP_TAC[branch] THEN REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_polyt0_slice_iter;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC;ADD_CLAUSES;
          ARITH_RULE `4*(8*i+4)=32*i+16`] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[split] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[mld_polyt0_pack] THEN SIMP_TAC[divmod;ARITH] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      REPEAT CONJ_TAC THEN MLDSA_POLYT_PACK_BYTE_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--14) THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;MAP;APPEND]]);;

let MLDSA_POLYT0_PACK_SLICE_FULL =
  mldsa_polyt_pack_slice_full (REWRITE_RULE[MAP;APPEND] MLDSA_POLYT0_PACK_SLICE)
    MLDSA_POLYT0_TRACE_BOUND 48 416 32;;
