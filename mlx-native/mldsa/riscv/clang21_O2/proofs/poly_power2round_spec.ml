(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_poly.ml";;

(* All three keypair_internal functions alias the low output with the
   input. The high output occupies a separate 1024-byte polynomial. *)
let mldsa_rv32_power2round_iter = new_definition
 `mldsa_rv32_power2round_iter (hi:int32) lo pc i =
    [EventJump(word(pc+0x71e0),word(if i+1<256 then pc+0x71b8 else pc+0x71e4),(i+1<256));
     EventStore(word_add lo (word(4*i)),4); EventStore(word_add hi (word(4*i)),4);
     EventLoad(word_add lo (word(4*i)),4)]`;;

let MLDSA_RV32_POWER2ROUND_BOUNDS_STMT =
 `!n hi lo pc. n<=256 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_power2round_iter hi lo pc))
                                 [lo,1024;hi,1024] [lo,1024;hi,1024]`;;

let MLDSA_RV32_POWER2ROUND_BOUNDS = assume_spec MLDSA_RV32_POWER2ROUND_BOUNDS_STMT;;

let MLDSA_RV32_POWER2ROUND_LOW_STMT =
 `!v:int32. word_sub v (word_and (word_add v (word 4095)) (word 4294959104)) = mld_power2round_lo v`;;

let MLDSA_RV32_POWER2ROUND_LOW = assume_spec MLDSA_RV32_POWER2ROUND_LOW_STMT;;

let MLDSA_NATIVE_POLY_POWER2ROUND_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mldsa_poly_power2round" (layout_range "mldsa_poly_power2round") in
  prove
   (`?trace. !e hi lo x pc ra addr_memcpy addr_memset addr_randombytes.
      aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 4 hi /\ aligned 4 lo /\ aligned 4 ra /\ nonoverlapping (hi,1024) (lo,1024) /\
      ALLPAIRS nonoverlapping [hi,1024;lo,1024] [word pc,libmldsa_size]
      ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs)
                (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc + mldsa_poly_power2round) /\ read RA s = ra /\ C_ARGUMENTS [hi;lo;lo] s /\
             (!j. j<256 ==> read(memory :> bytes32(word_add lo (word(4*j)))) s = x j) /\ read events s = e)
        (\s. read PC s = ra /\
             (!j. j<256 ==> read(memory :> bytes32(word_add hi (word(4*j)))) s = mld_poly_power2round_hi x j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add lo (word(4*j)))) s = mld_poly_power2round_lo x j) /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace hi lo pc ra /\
                   memaccess_inbounds e2 [lo,1024;hi,1024] [lo,1024;hi,1024]))
        (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(hi,1024);memory :> bytes(lo,1024)])`,
    EXISTS_TAC `\hi lo pc ra. CONS (EventJump(word(pc+0x71e4),ra,T))
                    (ENUMERATEL 256 (mldsa_rv32_power2round_iter hi lo pc))` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    W(fun (_,g) -> let s,pre = dest_abs(el 1 (snd(strip_comb g))) in
      let load = `aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
      MATCH_MP_TAC (ISPEC (mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC `256` `pc+0x71b8` `pc+0x71e4`
     `\i s. read RA s = ra /\ read A0 s = word_add hi (word(4*i)) /\
        read A1 s = word_add lo (word(4*i)) /\ read A2 s = word_add lo (word(4*i)) /\
        read A3 s = word_add lo (word 1024) /\ read A4 s = word 4095 /\ read A5 s = word 4294959104 /\
        (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add lo (word(4*j)))) s = x j) /\
        (!j. j<i ==> read(memory :> bytes32(word_add hi (word(4*j)))) s = mld_poly_power2round_hi x j) /\
        (!j. j<i ==> read(memory :> bytes32(word_add lo (word(4*j)))) s = mld_poly_power2round_lo x j) /\
        read events s = APPEND (ENUMERATEL i (mldsa_rv32_power2round_iter hi lo pc)) e` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned 4 (word_add hi (word(4*i)):int32) /\ aligned 4 (word_add lo (word(4*i)):int32)`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN
         ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
      SUBGOAL_THEN `read(memory :> bytes32(word_add lo (word(4*i)))) s0 = (x:num->int32) i`
        ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL];ALL_TAC] THEN
      SUBGOAL_THEN `!j. i+1<=j /\ j<256 ==> read(memory :> bytes32(word_add lo (word(4*j)))) s0 = (x:num->int32) j`
        ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i+1<=j ==> i<=j`];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--11) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN
      REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_power2round_iter;APPEND;GSYM APPEND_ASSOC;
        ARITH_RULE `j<i+1 <=> j<i \/ j=i`; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
        FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[mld_poly_power2round_hi;mld_poly_power2round_lo;mld_power2round_hi;
                  MLDSA_RV32_POWER2ROUND_LOW];
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
      EXISTS_TAC `CONS (EventJump(word(pc+0x71e4),ra,T)) (ENUMERATEL 256 (mldsa_rv32_power2round_iter hi lo pc))` THEN
      REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
      CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
                      MATCH_MP_TAC MLDSA_RV32_POWER2ROUND_BOUNDS THEN ARITH_TAC]]));;
