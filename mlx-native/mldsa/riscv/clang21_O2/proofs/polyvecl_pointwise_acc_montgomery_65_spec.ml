(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_dot_montgomery_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_dot_inputs.ml";;

let mldsa_rv32_dot65_events = new_definition
 `mldsa_rv32_dot65_events (r:int32) a b pc i =
    [EventJump(word(pc+0xd608),word(if i+1<256 then pc+0xd54c else pc+0xd60c),(i+1<256));
     EventStore(word_add r (word(4*i)),4);
     EventLoad(word_add b (word(4*(1024+i))),4);
     EventLoad(word_add a (word(4*(1024+i))),4);
     EventLoad(word_add b (word(4*(768+i))),4);
     EventLoad(word_add a (word(4*(768+i))),4);
     EventLoad(word_add b (word(4*(512+i))),4);
     EventLoad(word_add a (word(4*(512+i))),4);
     EventLoad(word_add b (word(4*(256+i))),4);
     EventLoad(word_add a (word(4*(256+i))),4);
     EventLoad(word_add b (word(4*(0+i))),4);
     EventLoad(word_add a (word(4*(0+i))),4)]`;;

let MLDSA_RV32_DOT65_BOUNDS_STMT =
 `!n r a b pc. n<=256 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_dot65_events r a b pc))
      [a,5120;b,5120;r,1024] [r,1024]`;;

let MLDSA_RV32_DOT65_BOUNDS = assume_spec MLDSA_RV32_DOT65_BOUNDS_STMT;;

let MLDSA_RV32_DOT65_EXEC = MLDSA_SIGNING_EXEC "mldsa65_polyvecl_pointwise_acc_montgomery"
  (layout_range "mldsa65_polyvecl_pointwise_acc_montgomery");;

let MLDSA_RV32_DOT65_INPUTS  = assuming_proofs (fun () ->
  map (fun (a,x,j,c,disp) -> a,x,j,MLDSA_RV32_DOT_ADDRESS_RULE c disp j)
  [`a:int32`,`x :num->int32`,0,2048,4294965248;
   `b:int32`,`y :num->int32`,0,2048,4294965248;
   `a:int32`,`x :num->int32`,1,2048,4294966272;
   `b:int32`,`y :num->int32`,1,2048,4294966272;
   `a:int32`,`x :num->int32`,2,4096,4294965248;
   `b:int32`,`y :num->int32`,2,2048,0;
   `a:int32`,`x :num->int32`,3,4096,4294966272;
   `b:int32`,`y :num->int32`,3,2048,1024;
   `a:int32`,`x :num->int32`,4,4096,0;
   `b:int32`,`y :num->int32`,4,4096,0]);;

let MLDSA_RV32_DOT65_STMT =
 `?f. !e r a b (x:num->int32) (y:num->int32) pc stackpointer ra mc ms rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
     aligned 4 r /\ aligned 4 a /\ aligned 4 b /\ aligned 4 ra /\ aligned 16 stackpointer /\
     nonoverlapping (r,1024) (word_sub stackpointer (word 16),16) /\
     ALLPAIRS nonoverlapping [(r,1024);word_sub stackpointer (word 16),16]
       [(a,5120);(b,5120);word pc,libmldsa_size]
     ==> ensures riscv
       (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
            read PC s = word(pc + mldsa65_polyvecl_pointwise_acc_montgomery) /\ read SP s = stackpointer /\ read RA s = ra /\ C_ARGUMENTS [r;a;b] s /\
            (!j. j<1280 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
            (!j. j<1280 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\ read events s = e)
       (\s. read PC s = ra /\
            (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s = mld_polyvec_pointwise_acc_montgomery 5 x y j) /\
            (?e2. read events s = APPEND e2 e /\ e2 = f r a b pc (word_sub stackpointer (word 16)) ra /\
                 memaccess_inbounds e2 [a,5120;b,5120;r,1024;word_sub stackpointer (word 16),16]
                                      [r,1024;word_sub stackpointer (word 16),16]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,1024);memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLDSA_RV32_DOT65_INIT_TAC =
  EXISTS_TAC `\r a b pc (sp:int32) ra. APPEND [EventJump(word(pc+0xd620),ra,T);EventLoad(word_add sp (word 0),4);EventLoad(word_add sp (word 4),4);EventLoad(word_add sp (word 8),4);EventLoad(word_add sp (word 12),4)] (APPEND (ENUMERATEL 256 (mldsa_rv32_dot65_events r a b pc)) [EventStore(word_add sp (word 0),4);EventStore(word_add sp (word 4),4);EventStore(word_add sp (word 8),4);EventStore(word_add sp (word 12),4)])` THEN
  MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;`b:int32`;`x:num->int32`;`y:num->int32`;`pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`mc:num`;`ms:num`;`rb:num`] THEN
  REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun (n,r) -> ENSURES_PRESERVED_TAC n r)
   ["initial_S0",`S0`;"initial_S1",`S1`;"initial_S2",`S2`;"initial_S3",`S3`] THEN
    W(fun (_,g) -> let s,pre = dest_abs(el 1 (snd(strip_comb g))) in
      let load = `aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
      MATCH_MP_TAC (ISPEC (mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `256` `pc+0xd54c` `pc+0xd60c`
   `\i s. read SP s = sp /\
         read RA s = ra /\
         read A0 s = word_add r (word(4*i)) /\
         read A1 s = word_add a (word(2048+4*i)) /\
         read A2 s = word_add b (word(2048+4*i)) /\
         read A3 s = word_add r (word 1024) /\
         read A4 s = word_add b (word(4096+4*i)) /\
         read A5 s = word_add a (word(4096+4*i)) /\
         read A6 s = word 58728449 /\
         read A7 s = word 4286586879 /\
         read(memory :> bytes32(word_add sp (word 12))) s = initial_S0 /\
         read(memory :> bytes32(word_add sp (word 8))) s = initial_S1 /\
         read(memory :> bytes32(word_add sp (word 4))) s = initial_S2 /\
         read(memory :> bytes32(word_add sp (word 0))) s = initial_S3 /\
         (!j. j<1280 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
         (!j. j<1280 ==> read(memory :> bytes32(word_add b (word(4*j)))) s = y j) /\
         (!j. j<i ==> read(memory :> bytes32(word_add r (word(4*j)))) s = mld_polyvec_pointwise_acc_montgomery 5 x y j) /\
         read events s = APPEND (ENUMERATEL i (mldsa_rv32_dot65_events r a b pc)) (APPEND [EventStore(word_add sp (word 0),4);EventStore(word_add sp (word 4),4);EventStore(word_add sp (word 8),4);EventStore(word_add sp (word 12),4)] e)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC MLDSA_RV32_DOT65_EXEC (1--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
    ALL_TAC;
    ENSURES_INIT_TAC "s0" THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN RV32_IMAGE_STEPS_TAC MLDSA_RV32_DOT65_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;WORD_ADD_0] THEN
    EXISTS_TAC `APPEND [EventJump(word(pc+0xd620),ra,T);EventLoad(word_add sp (word 0),4);EventLoad(word_add sp (word 4),4);EventLoad(word_add sp (word 8),4);EventLoad(word_add sp (word 12),4)] (APPEND (ENUMERATEL 256 (mldsa_rv32_dot65_events r a b pc)) [EventStore(word_add sp (word 0),4);EventStore(word_add sp (word 4),4);EventStore(word_add sp (word 8),4);EventStore(word_add sp (word 12),4)])` THEN
    REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;WORD_ADD_0] THEN
    MP_TAC(SPECL [`256`;`r:int32`;`a:int32`;`b:int32`;`pc:num`] MLDSA_RV32_DOT65_BOUNDS) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];;

let MLDSA_NATIVE_POLYVECL_POINTWISE_ACC_MONTGOMERY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_RV32_DOT65_STMT;;
