(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_2_spec.ml";;

let mldsa_rv32_eta4_iter = new_definition
 `mldsa_rv32_eta4_iter (d:int32) a pc i =
   [EventJump(word(pc+0xd338),word(if i+1<128 then pc+0xd314 else pc+0xd33c),(i+1<128));
    EventStore(word_add d (word i),1);EventLoad(word_add a (word(8*i+4)),1);
    EventLoad(word_add a (word(8*i)),1)]`;;

let MLDSA_RV32_ETA4_BOUNDS_STMT =
 `!n d a pc. n <= 128 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_eta4_iter d a pc))
                                               [a,1024;d,128] [d,128]`;;

let MLDSA_RV32_ETA4_BOUNDS = assume_spec MLDSA_RV32_ETA4_BOUNDS_STMT;;

let MLDSA_RV32_ETA4_BRANCH_STMT =
 `!d:int32 i. i<128 ==> (~(word_add (word_add d (word i)) (word 1) = word_add d (word 128)) <=> i+1<128)`;;

let MLDSA_RV32_ETA4_BRANCH = assume_spec MLDSA_RV32_ETA4_BRANCH_STMT;;

let MLDSA_ETA4_INPUT_STMT =
 `word_add (word_add a (word(8*i+4))) (word 4294967292):int32 = word_add a (word(8*i))`;;

let MLDSA_ETA4_INPUT = assume_spec MLDSA_ETA4_INPUT_STMT;;

let MLDSA_ETA4_PAIR_STMT =
 `!(u:int32) (v:int32).
    word_zx(word_or (word_sub (word 64) (word_shl (word_zx (word_zx v:byte):int32) 4))
                    (word_sub (word 4) (word_zx (word_zx u:byte):int32))):byte =
    word_or (word_zx (word_sub (word 4) u):byte) (word_shl (word_zx (word_sub (word 4) v):byte) 4)`;;

let MLDSA_ETA4_PAIR = assume_spec MLDSA_ETA4_PAIR_STMT;;

let MLDSA65_POLYETA_PACK_SEGMENT_FULL  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mldsa65_polyeta_pack" (layout_range "mldsa65_polyeta_pack") in
  prove
   (`!e d a x pc stackpointer ra.
       aligned 4 (word pc:int32) /\ aligned 4 stackpointer /\ aligned 4 ra /\
       nonoverlapping (word_sub stackpointer (word 16),16) (d,128) /\
       ALLPAIRS nonoverlapping [word_sub stackpointer (word 16),16;d,128] [word pc,libmldsa_size;a,1024]
       ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
              read PC s = word(pc + mldsa65_polyeta_pack) /\ read SP s = stackpointer /\ read RA s = ra /\
              C_ARGUMENTS [d;a] s /\ read events s = e /\
              (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j))
         (\s. read PC s = ra /\ read SP s = stackpointer /\
              (!j. j<128 ==> read(memory :> bytes8(word_add d (word j))) s = mld_polyeta_pack_4 x j) /\
              read events s = APPEND [EventJump(word(pc+0xd34c),ra,T);
                    EventStore(word_add (word_sub stackpointer (word 16)) (word 12),4);
                    EventStore(word_add (word_sub stackpointer (word 16)) (word 8),4)]
                 (APPEND (ENUMERATEL 128 (mldsa_rv32_eta4_iter d a pc)) e))
         (MAYCHANGE [PC;SP;A0;A1;A2;A3;A4;A5;A6] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(d,128);memory :> bytes(word_sub stackpointer (word 16),16)])`,
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`x:num->int32`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES;
                WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `128` `pc+0xd314` `pc+0xd33c`
     `\i s. read SP s = sp /\ read RA s = ra /\ read A0 s = word_add d (word i) /\
            read A1 s = word_add a (word(8*i+4)) /\ read A2 s = word_add d (word 128) /\
            read A3 s = word 4 /\ read A4 s = word 64 /\
            (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
            (!j. j<i ==> read(memory :> bytes8(word_add d (word j))) s = mld_polyeta_pack_4 x j) /\
            read events s = APPEND (ENUMERATEL i (mldsa_rv32_eta4_iter d a pc)) e` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN
       `read(memory :> bytes8(word_add (word_add a (word(8*i+4))) (word 4294967292))) s0 =
          word_zx((x:num->int32)(2*i)) /\
        read(memory :> bytes8(word_add a (word(8*i+4)))) s0 = word_zx(x(2*i+1))`
       STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MLDSA_PACK_READ_LOW8 THEN
        REWRITE_TAC[MLDSA_ETA4_INPUT; ARITH_RULE `8*i = 4*(2*i)`;
                    ARITH_RULE `8*i+4 = 4*(2*i+1)`] THEN
        ASM_SIMP_TAC[ARITH_RULE `i<128 ==> 2*i<256 /\ 2*i+1<256`]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if free_in `word 4294967292:int32` (concl th) then
        ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th) else failwith "signed offset") THEN
      RISCV_VERBOSE_STEP_TAC exec "s1" THEN
      SUBGOAL_THEN `read A5 s1 = word_zx(word_zx((x:num->int32)(2*i)):byte):int32` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCARD_OLDSTATE_TAC "s1" THEN
      RV32_IMAGE_STEPS_TAC exec (2--10) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_ETA4_BRANCH] THEN
      REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      REWRITE_TAC[ENUMERATEL_ADD1; mldsa_rv32_eta4_iter; APPEND; GSYM APPEND_ASSOC;
                  MLDSA_ETA4_INPUT;
                  ARITH_RULE `j<i+1 <=> j<i \/ j=i`; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
                  FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[mld_polyeta_pack_4;LET_DEF;LET_END_DEF;ADD_CLAUSES] THEN MATCH_ACCEPT_TAC MLDSA_ETA4_PAIR;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD; APPEND]]));;

let MLDSA_NATIVE_POLYETA_PACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pack_image_full MLDSA65_POLYETA_PACK_SEGMENT_FULL MLDSA_RV32_ETA4_BOUNDS 16 128 128);;
