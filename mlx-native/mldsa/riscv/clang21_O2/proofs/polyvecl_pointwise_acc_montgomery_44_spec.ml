(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_dot_montgomery_spec.ml";;

let mldsa_rv32_dot44_events = new_definition
 `mldsa_rv32_dot44_events (r:int32) a b pc i =
    [EventJump(word(pc+0x8f20),word(if i+1<256 then pc+0x8e8c else pc+0x8f24),(i+1<256));
     EventStore(word_add r (word(4*i)),4);
     EventLoad(word_add b (word(4*(768+i))),4);
     EventLoad(word_add a (word(4*(768+i))),4);
     EventLoad(word_add b (word(4*(512+i))),4);
     EventLoad(word_add a (word(4*(512+i))),4);
     EventLoad(word_add b (word(4*(256+i))),4);
     EventLoad(word_add a (word(4*(256+i))),4);
     EventLoad(word_add b (word(4*(0+i))),4);
     EventLoad(word_add a (word(4*(0+i))),4)]`;;

let MLDSA_RV32_DOT44_BOUNDS_STMT =
 `!n r a b pc. n <= 256 ==> memaccess_inbounds
      (ENUMERATEL n (mldsa_rv32_dot44_events r a b pc))
      [a,4096;b,4096;r,1024] [r,1024]`;;

let MLDSA_RV32_DOT44_BOUNDS = assume_spec MLDSA_RV32_DOT44_BOUNDS_STMT;;

let MLDSA_RV32_DOT44_EXEC = MLDSA_SIGNING_EXEC "mldsa44_polyvecl_pointwise_acc_montgomery"
  (layout_range "mldsa44_polyvecl_pointwise_acc_montgomery");;

let MLDSA_RV32_DOT44_ADDRESSES  = assuming_proofs (fun () ->
  map (fun (n,k) ->
  prove(vsubst [mk_small_numeral n,`disp:num`; mk_small_numeral k,`off:num`]
    `word_add (word_add a (word(2048 + 4*i))) (word disp):int32 =
     word_add a (word(4*(off+i)))`, REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD;
       WORD_RULE `word_add (word_add a (word_add x y)) z:int32 =
                  word_add a (word_add (word_add x z) y)`] THEN
     CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REFL_TAC)) [4294965248,0;4294966272,256;0,512;1024,768]);;

let MLDSA_RV32_DOT44_STMT =
 `?trace. !e r a b (x:num->int32) (y:num->int32) pc ra mc ms rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
     aligned 4 r /\ aligned 4 a /\ aligned 4 b /\ aligned 4 ra /\
     ALL (nonoverlapping (r,1024)) [a,4096;b,4096;word pc,libmldsa_size]
     ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
            read PC s = word(pc + mldsa44_polyvecl_pointwise_acc_montgomery) /\ read RA s = ra /\ C_ARGUMENTS [r;a;b] s /\
            (!j. j<1024 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
            (!j. j<1024 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\
            read events s = e)
       (\s. read PC s = ra /\
            (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s =
                            mld_polyvec_pointwise_acc_montgomery 4 x y j) /\
            (?e2. read events s = APPEND e2 e /\ e2 = trace r a b pc ra /\
                  memaccess_inbounds e2 [a,4096;b,4096;r,1024] [r,1024]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,1024)])`;;

let MLDSA_RV32_DOT44_INIT_TAC =
  EXISTS_TAC `\r a b pc ra. CONS (EventJump(word(pc+0x8f24),ra,T))
                  (ENUMERATEL 256 (mldsa_rv32_dot44_events r a b pc))` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    W(fun (_,g) -> let s,pre = dest_abs(el 1 (snd(strip_comb g))) in
      let load = `aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
      MATCH_MP_TAC (ISPEC (mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0x8e8c` `pc+0x8f24`
    `\i s. read RA s = ra /\ read A0 s = word_add r (word(4*i)) /\
         read A1 s = word_add a (word(2048+4*i)) /\ read A2 s = word_add b (word(2048+4*i)) /\
         read A3 s = word_add r (word 1024) /\ read A4 s = word 58728449 /\ read A5 s = word 4286586879 /\
         (!j. j<1024 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
         (!j. j<1024 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\
         (!j. j<i ==> read(memory :> bytes32(word_add r (word(4*j)))) s = mld_polyvec_pointwise_acc_montgomery 4 x y j) /\
         read events s = APPEND (ENUMERATEL i (mldsa_rv32_dot44_events r a b pc)) e` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA_RV32_DOT44_EXEC (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA_RV32_DOT44_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    EXISTS_TAC `CONS (EventJump(word(pc+0x8f24),ra,T)) (ENUMERATEL 256 (mldsa_rv32_dot44_events r a b pc))` THEN
    REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC; MATCH_MP_TAC MLDSA_RV32_DOT44_BOUNDS THEN ARITH_TAC]];;

let MLDSA_RV32_DOT44_READ_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun n -> MAP_EVERY (fun (a,x) ->
    let at = vsubst [a,`src:int32`;x,`v:num->int32`;mk_small_numeral n,`off:num`] in
    SUBGOAL_THEN (at `aligned 4 (word_add src (word(4*(off+i))):int32) /\
       read(memory :> bytes32(word_add src (word(4*(off+i))))) s0 = v(off+i)`)
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
          CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
        ALL_TAC]) [`a:int32`,`x:num->int32`;`b:int32`,`y:num->int32`]) [0;256;512;768] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  SUBGOAL_THEN `aligned 4 (word_add r (word(4*i)):int32)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC];;

let MLDSA_RV32_DOT44_INPUTS_TAC =
  MAP_EVERY (fun (addr,off) -> MAP_EVERY (fun (a,x) ->
    let th = INST [a,`a:int32`] addr in
    MAP_EVERY (fun eq ->
      let at = vsubst [lhs(concl eq),`p:int32`;x,`v:num->int32`;mk_small_numeral off,`off:num`] in
      SUBGOAL_THEN (at `aligned 4 p /\ read(memory :> bytes32 p) s0 = v(off+i)`) STRIP_ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[eq] THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC])
      [REWRITE_RULE[WORD_ADD_0] th;REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th])
    [`a:int32`,`x:num->int32`;`b:int32`,`y:num->int32`])
    (zip MLDSA_RV32_DOT44_ADDRESSES [0;256;512;768]);;

let MLDSA_RV32_DOT44_VALUE_TAC  = assuming_proofs (fun () ->
  MLDSA_RV32_DOT_VALUE_TAC (MLDSA_RV32_DOT_EXPAND 4));;

let MLDSA_RV32_DOT44_ITER_TAC =
  MLDSA_RV32_DOT44_READ_TAC THEN MLDSA_RV32_DOT44_INPUTS_TAC THEN
  RV32_IMAGE_STEPS_TAC MLDSA_RV32_DOT44_EXEC (1--38) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_RV32_POLY_LOOP_BRANCH] THEN
  REPEAT CONJ_TAC THEN
  TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_dot44_events;APPEND;GSYM APPEND_ASSOC;
    ARITH_RULE `j<i+1 <=> j<i \/ j=i`;TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
    FORALL_AND_THM;FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC(MLDSA_RV32_DOT44_ADDRESSES @ map (REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD])
              MLDSA_RV32_DOT44_ADDRESSES) THEN
  REWRITE_TAC[REWRITE_RULE[WORD_ADD_0] (el 2 MLDSA_RV32_DOT44_ADDRESSES);ADD_CLAUSES] THEN
  TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN MLDSA_RV32_DOT44_VALUE_TAC;;

let MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_RV32_DOT44_STMT;;
