(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_poly.ml";;

(* Both routines update 256 words in place. Only the instruction offsets,
   live constants and pointwise word computation differ. *)
let mldsa_poly_update_loop_events = new_definition
 `mldsa_poly_update_loop_events head ret (a:int32) pc i =
   [EventJump(word(pc+(ret-4)),word(if i+1<256 then pc+head else pc+ret),(i+1<256));
    EventStore(word_add a (word(4*i)),4);EventLoad(word_add a (word(4*i)),4)]`;;

let MLDSA_POLY_UPDATE_INBOUNDS_STMT =
 `!n h r a pc. n<=256 ==>
    memaccess_inbounds (ENUMERATEL n (mldsa_poly_update_loop_events h r a pc)) [a,1024] [a,1024]`;;

let MLDSA_POLY_UPDATE_INBOUNDS = assume_spec MLDSA_POLY_UPDATE_INBOUNDS_STMT;;

let mldsa_poly_update_full_stmt image mc entry size op regs =
  let imports = [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] in
  let off = mk_small_numeral entry in
  let layout,code,at_pc,extra = if image then
    `aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
      nonoverlapping (a:int32,1024) (word pc,libmldsa_size)`,
    `\s. ALL (\(addr,bs). bytes_loaded s addr bs)
       (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)`,
    vsubst [off,`off:num`] `word(pc+off):int32`,imports
   else
    vsubst [mk_small_numeral size,`k:num`] `nonoverlapping (a:int32,1024) (word pc,k)`,
    vsubst [lhs(concl mc),`bs:byte list`] `\s. aligned_bytes_loaded s (word pc) bs`,
    `word pc:int32`,[] in
  let body = vsubst [layout,`layout:bool`;code,`code:riscvstate->bool`;at_pc,`at_pc:int32`;
                     op,`op:(num->int32)->num->int32`;regs,`regs:((riscvstate,int32)component)list`]
    `aligned 4 a /\ aligned 4 returnaddress /\ layout ==> ensures riscv
     (\s. code s /\ read PC s = at_pc /\ read RA s = returnaddress /\ C_ARGUMENTS [a] s /\
          (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
          read events s = e)
     (\s. read PC s = returnaddress /\
          (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = op x j) /\
          (?e2. read events s = APPEND e2 e /\ e2 = f_events a (pc:num) returnaddress /\
                memaccess_inbounds e2 [a,1024] [a,1024]))
     (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])` in
  mk_exists(`f_events:int32->num->int32->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`a:int32`;`x:num->int32`;`pc:num`;
                    `returnaddress:int32`] @ extra,rhs(concl(DEPTH_CONV BETA_CONV body))));;

let mldsa_poly_update_full_tac mc size head opdef constants arith =
  let exec = RISCV_MK_EXEC_RULE mc and ret = size-4 in
  let sub = vsubst [mk_small_numeral head,`head:num`;mk_small_numeral ret,`ret:num`;
                    fst(strip_comb(lhs(concl(SPEC_ALL opdef)))),`op:(num->int32)->num->int32`] in
  let events = sub `\a pc ra. CONS (EventJump(word(pc+ret),ra:int32,T))
                     (ENUMERATEL 256 (mldsa_poly_update_loop_events head ret a pc))` in
  let inv = sub (vsubst [constants,`constants:riscvstate->bool`]
    `\i s. read RA s = returnaddress /\ read A0 s = word_add a (word(4*i)) /\
          read A1 s = word_add a (word 1024) /\ constants s /\
          (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
          (!j. j<i ==> read(memory :> bytes32(word_add a (word(4*j)))) s = op x j) /\
          read events s = APPEND (ENUMERATEL i (mldsa_poly_update_loop_events head ret a pc)) e`) in
  EXISTS_TAC events THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `256` (sub `pc+head`) (sub `pc+ret`) inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--(head/4)) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*i)):int32)` ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes32(word_add a (word(4*i)))) s0 = (x:num->int32) i`
      ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. i+1<=j /\ j<256 ==>
      read(memory :> bytes32(word_add a (word(4*j)))) s0 = (x:num->int32) j`
      ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i+1<=j ==> i<=j`]; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--((ret-head)/4)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
                  FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[opdef;arith];
      REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;mldsa_poly_update_loop_events;APPEND] THEN
      CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN REWRITE_TAC[]];
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN EXISTS_TAC (sub
     `CONS (EventJump(word(pc+ret),returnaddress:int32,T))
           (ENUMERATEL 256 (mldsa_poly_update_loop_events head ret a pc))`) THEN
    REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC; MATCH_MP_TAC MLDSA_POLY_UPDATE_INBOUNDS THEN ARITH_TAC]];;
