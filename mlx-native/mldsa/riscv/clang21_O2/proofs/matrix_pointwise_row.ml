(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;
needs "mldsa/model/mldsa_native_polyvec.ml";;

(* Both entries multiply the row index by the row size in bytes and
   tail-call their vector dot product with the caller's stack and RA. *)
let mldsa_matrix_row_with_stack level k l depth entry target dot_full =
  let num=mk_small_numeral in
  let at=vsubst(map (fun (n,t)->num n,t)
    [k,`k:num`; l,`l:num`; 256*l,`width:num`; 1024*l,`stride:num`;
     256*k*l,`total:num`; depth,`depth:num`;entry,`entry:num`;entry+20,`tail:num`;target,`target:num`]) in
  let row=at `word_add mat (word(stride*i)):int32` in
  let addr=prove(at `!mat:int32 i j. word_add (word_add mat (word(stride*i))) (word(4*j)) =
    word_add mat (word(4*(width*i+j)))`,REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC) in
  let within=ARITH_RULE(at `i<k /\ j<width ==> width*i+j<total`) in
  let offset=if l=5 then
    prove(at `!i. word_add (word_shl (word i) 12) (word_shl (word i) 10):int32=word(stride*i)`,
      REWRITE_TAC[WORD_SHL_WORD;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
      GEN_TAC THEN AP_TERM_TAC THEN ARITH_TAC)
    else prove(at `!i. word_sub (word_shl (word i) 13) (word_shl (word i) 10):int32=word(stride*i)`,
      REWRITE_TAC[WORD_SHL_WORD;WORD_RULE `word_sub a b:int32=c <=> a=word_add c b`;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN GEN_TAC THEN AP_TERM_TAC THEN ARITH_TAC) in
  let coeff=CONV_RULE(DEPTH_CONV NUM_RED_CONV) (SPEC(num l) MLD_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_COEFF) in
  let exec=MLDSA_SIGNING_EXEC ("keypair_matrix_row" ^ string_of_int level) (entry,entry+24) in
  prove(at `?trace. !e r mat b i (x:num->int32) (y:num->int32) pc sp ra mc ms rb.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ i<k /\
     aligned 4 r /\ aligned 4 mat /\ aligned 4 b /\ aligned 4 ra /\ aligned 16 sp /\
     nonoverlapping (r,1024) (word_sub sp (word depth),depth) /\
     ALLPAIRS nonoverlapping [r,1024;word_sub sp (word depth),depth]
                             [word_add mat (word(stride*i)),stride;b,stride;word pc,libmldsa_size] ==>
     ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
           read PC s=word(pc+entry) /\ read SP s=sp /\ read RA s=ra /\ C_ARGUMENTS [r;mat;b;word i] s /\
           (!j. j<total ==> read(memory :> bytes32(word_add mat (word(4*j)))) s=x j) /\
           (!j. j<width ==> read(memory :> bytes32(word_add b (word(4*j)))) s=y j) /\ read events s=e)
      (\s. read PC s=ra /\ (!j. j<256 ==> read(memory :> bytes32(word_add r (word(4*j)))) s=
              mld_polyvec_matrix_pointwise_montgomery l x y (256*i+j)) /\
           (?es. read events s=APPEND es e /\ es=trace r mat b i pc sp ra /\
             memaccess_inbounds es [word_add mat (word(stride*i)),stride;b,stride;r,1024;word_sub sp (word depth),depth]
                                    [r,1024;word_sub sp (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,1024);memory :> bytes(word_sub sp (word depth),depth)])`,
    X_CHOOSE_THEN `dot:int32->int32->int32->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "dot") dot_full THEN
    EXISTS_TAC(at `\r mat b i pc sp ra. APPEND ((dot:int32->int32->int32->num->int32->int32->(32 address_uarch_event)list)
       r (word_add mat (word(stride*i))) b pc (word_sub sp (word depth)) ra) [EventJump(word(pc+tail):int32,word(pc+target),T)]`) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN SUBGOAL_THEN(at `aligned 4 (word_add mat (word(stride*i)):int32)`) ASSUME_TAC THENL
     [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN
    RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) 6 THEN
    SUBGOAL_THEN(at `!j. j<width ==> read(memory :> bytes32(word_add (word_add mat (word(stride*i))) (word(4*j)))) s6=x(width*i+j)`)
     ASSUME_TAC THENL [ASM_SIMP_TAC[addr;within];ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN
    MLDSA_SPONGE_CALL_TAC exec "dot" [`read events s`;`r:int32`;row;`b:int32`;at `\j. x(width*i+j):int32`;`y:num->int32`;
      `pc:num`;`sp:int32`;`ra:int32`;`mc:num`;`ms:num`;`rb:num`] 7 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[coeff;MESON[] `(?es. P es /\ es=a /\ Q es) <=> P a /\ Q a`;GSYM APPEND_ASSOC;APPEND] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
