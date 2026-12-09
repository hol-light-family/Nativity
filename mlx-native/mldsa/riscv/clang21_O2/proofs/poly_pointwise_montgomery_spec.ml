(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/proofs/ntt_montgomery_spec.ml";;

let mldsa_rv32_pointwise_montgomery_iter = new_definition
 `mldsa_rv32_pointwise_montgomery_iter (r:int32) b pc i =
    [EventJump(word(pc+0x71a0),word(if i+1<256 then pc+0x7170 else pc+0x71a4),(i+1<256));
     EventStore(word_add r (word(4*i)),4); EventLoad(word_add b (word(4*i)),4);
     EventLoad(word_add r (word(4*i)),4)]`;;

let MLDSA_RV32_POINTWISE_MONTGOMERY_BOUNDS_STMT =
 `!n r b pc. n<=256 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_pointwise_montgomery_iter r b pc))
                                 [r,1024;b,1024] [r,1024]`;;

let MLDSA_RV32_POINTWISE_MONTGOMERY_BOUNDS = assume_spec MLDSA_RV32_POINTWISE_MONTGOMERY_BOUNDS_STMT;;

let MLDSA_RV32_POINTWISE_PRODUCT = CONV_RULE(DEPTH_CONV WORD_RED_CONV)
  (REWRITE_RULE[riscv_mulh] RV32_MLD_FQMUL);;

let MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mldsa_poly_pointwise_montgomery"
    (layout_range "mldsa_poly_pointwise_montgomery") in
  prove
   (`?trace. !e r b x y pc ra addr_memcpy addr_memset addr_randombytes.
      aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 4 r /\ aligned 4 b /\ aligned 4 ra /\ nonoverlapping (r,1024) (b,1024) /\
      nonoverlapping (r,1024) (word pc,libmldsa_size)
      ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs)
                (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc + mldsa_poly_pointwise_montgomery) /\ read RA s = ra /\ C_ARGUMENTS [r;b] s /\
             (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s = x j) /\
             (!j. j<256 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\ read events s = e)
        (\s. read PC s = ra /\
             (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s = mld_poly_pointwise_montgomery x y j) /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace r b pc ra /\
                   memaccess_inbounds e2 [r,1024;b,1024] [r,1024]))
        (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(r,1024)])`,
    EXISTS_TAC `\r b pc ra. CONS (EventJump(word(pc+0x71a4),ra,T))
                    (ENUMERATEL 256 (mldsa_rv32_pointwise_montgomery_iter r b pc))` THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    W(fun (_,g) -> let s,pre = dest_abs(el 1 (snd(strip_comb g))) in
      let load = `aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
      MATCH_MP_TAC (ISPEC (mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC `256` `pc+0x7170` `pc+0x71a4`
     `\i s. read RA s = ra /\ read A0 s = word_add r (word(4*i)) /\
        read A1 s = word_add b (word(4*i)) /\ read A2 s = word_add b (word 1024) /\
        read A3 s = word 58728449 /\ read A4 s = word 4286586879 /\
        (!j. i<=j /\ j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s = x j) /\
        (!j. j<i ==> read(memory :> bytes32(word_add r (word(4*j)))) s = mld_poly_pointwise_montgomery x y j) /\
        (!j. j<256 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\
        read events s = APPEND (ENUMERATEL i (mldsa_rv32_pointwise_montgomery_iter r b pc)) e` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;LE_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned 4 (word_add r (word(4*i)):int32) /\ aligned 4 (word_add b (word(4*i)):int32)`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN
         ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
      SUBGOAL_THEN `read(memory :> bytes32(word_add r (word(4*i)))) s0 = (x:num->int32) i /\
                   read(memory :> bytes32(word_add b (word(4*i)))) s0 = (y:num->int32) i`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LE_REFL];ALL_TAC] THEN
      SUBGOAL_THEN `!j. i+1<=j /\ j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s0 = (x:num->int32) j`
        ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `i+1<=j ==> i<=j`];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--13) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN
      REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_pointwise_montgomery_iter;APPEND;GSYM APPEND_ASSOC;
        ARITH_RULE `j<i+1 <=> j<i \/ j=i`; TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
        FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[VAL_WORD_0;LT_NZ;VAL_EQ_0;GSYM WORD_BITVAL;MLDSA_RV32_POINTWISE_PRODUCT] THEN
      REWRITE_TAC[mld_poly_pointwise_montgomery;mld_fqmul;WORD_MUL_SYM];
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
      EXISTS_TAC `CONS (EventJump(word(pc+0x71a4),ra,T)) (ENUMERATEL 256 (mldsa_rv32_pointwise_montgomery_iter r b pc))` THEN
      REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
      CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
                      MATCH_MP_TAC MLDSA_RV32_POINTWISE_MONTGOMERY_BOUNDS THEN ARITH_TAC]]));;
