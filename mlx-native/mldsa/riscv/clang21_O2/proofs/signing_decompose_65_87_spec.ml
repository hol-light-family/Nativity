(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_rounding.ml";;

needs "lib/riscv/image_lift.ml";;

(* The high four bits come from a logical shift after truncation.
   Multiplication by 1025 is implemented as a shift and an addition. *)
let MLDSA_SIGNING_DECOMPOSE32_HI_STMT =
 `!v:int32. let f = word_ishr (word_add v (word 127)) 7 in
    let g = word_add f (word 2046) in
    word_ushr (word_shl (word_add (word_add (word_shl g 10) g) (word 2)) 6) 28 = mld_decompose_hi_32 v`;;

let MLDSA_SIGNING_DECOMPOSE32_HI = assume_spec MLDSA_SIGNING_DECOMPOSE32_HI_STMT;;

let MLDSA_SIGNING_DECOMPOSE32_LO_STMT =
 `!v:int32. let h=mld_decompose_hi_32 v in
    let a=word_add (word_sub (word_shl h 9) (word_shl h 19)) v in
    word_xor (word_and (word_xor (word_add a (word 4286586879)) a)
                               (mld_ct_cmask_neg(word_sub (word 4190208) a))) a = mld_decompose_lo_32 v`;;

let MLDSA_SIGNING_DECOMPOSE32_LO = assume_spec MLDSA_SIGNING_DECOMPOSE32_LO_STMT;;

let mldsa_signing_decompose32_iter = new_definition
 `mldsa_signing_decompose32_iter body (h:int32) a pc i =
   [EventJump(word(pc+body+108),word(if i+1<256 then pc+body else pc+body+112),(i+1<256));
    EventStore(word_add a (word(4*i)),4);EventStore(word_add a (word(4*i)),4);
    EventStore(word_add h (word(4*i)),4);EventLoad(word_add a (word(4*i)),4)]`;;

let MLDSA_SIGNING_DECOMPOSE32_BOUNDS_STMT =
 `!n h a pc body. n<=256 ==> memaccess_inbounds (ENUMERATEL n (mldsa_signing_decompose32_iter body h a pc))
                                  [a,1024;h,1024] [a,1024;h,1024]`;;

let MLDSA_SIGNING_DECOMPOSE32_BOUNDS = assume_spec MLDSA_SIGNING_DECOMPOSE32_BOUNDS_STMT;;

let mldsa_signing_decompose32 name entry =
  let at=vsubst[mk_small_numeral entry,`entry:num`;mk_small_numeral(entry+16),`body:num`;mk_small_numeral(entry+128),`tailpc:num`] in
  prove (at `?trace. !e h a x pc ra cp ms rb.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 h /\ aligned 4 a /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [h,1024;a,1024;word pc,libmldsa_size] ==>
    ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ C_ARGUMENTS [h;a] s /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s = e)
      (\s. read PC s = ra /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = mld_poly_decompose_hi_32 x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_poly_decompose_lo_32 x i) /\
           read events s = APPEND (trace h a pc ra) e /\ memaccess_inbounds (trace h a pc ra) [a,1024;h,1024] [a,1024;h,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(h,1024);memory :> bytes(a,1024)])`,
  let exec=MLDSA_SIGNING_EXEC name (entry,entry+132) in
  let hi=REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE32_HI
  and lo=REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_SIGNING_DECOMPOSE32_LO in
  EXISTS_TAC (at `\h a pc ra. CONS (EventJump(word(pc+tailpc),ra:int32,T))
                             (ENUMERATEL 256 (mldsa_signing_decompose32_iter body h a pc))`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  W(fun (_,g) -> let s,pre=dest_abs(el 1(snd(strip_comb g))) in
    let load=`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
    MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `256` (at `pc+body`) (at `pc+tailpc`)
    (at `\i s. read RA s = ra /\ read A0 s = word_add h (word(4*i)) /\ read A1 s = word_add a (word(4*i)) /\
           read A2 s = word_add h (word 1024) /\ read A3 s = word 4286586879 /\ read A4 s = word 4190208 /\
           (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add h (word(4*j)))) s = mld_poly_decompose_hi_32 x j) /\
           (!j. j<i ==> read(memory :> bytes32(word_add a (word(4*j)))) s = mld_poly_decompose_lo_32 x j) /\
           read events s = APPEND (ENUMERATEL i (mldsa_signing_decompose32_iter body h a pc)) e`) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned 4 (word_add h (word(4*i)):int32) /\ aligned 4 (word_add a (word(4*i)):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `read(memory :> bytes32(word_add a (word(4*i)))) s0 = (x:num->int32) i` ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `!j. i+1<=j /\ j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s0 = (x:num->int32) j` ASSUME_TAC THENL
      [ASM_SIMP_TAC[ARITH_RULE `i+1<=j ==> i<=j`];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--28) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN REPEAT CONJ_TAC THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    REWRITE_TAC[GSYM ADD_ASSOC;ENUMERATEL_ADD1;mldsa_signing_decompose32_iter;APPEND;GSYM APPEND_ASSOC;
      ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;FORALL_AND_THM;FORALL_UNWIND_THM2] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[mld_poly_decompose_hi_32;mld_poly_decompose_lo_32;MLDSA_SIGNING_CMASK;
      BITBLAST_RULE `word_xor v (word 4294967295):int32 = word_not v`;hi;lo] THEN
    TRY(COND_CASES_TAC THEN REWRITE_TAC[]);
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
    CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC MLDSA_SIGNING_DECOMPOSE32_BOUNDS THEN ARITH_TAC]]);;

let MLDSA_NATIVE_POLY_DECOMPOSE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_decompose32 "sign_poly_decompose_65" (layout "mldsa65_poly_decompose"));;

let MLDSA_NATIVE_POLY_DECOMPOSE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_decompose32 "sign_poly_decompose_87" (layout "mldsa87_poly_decompose"));;
