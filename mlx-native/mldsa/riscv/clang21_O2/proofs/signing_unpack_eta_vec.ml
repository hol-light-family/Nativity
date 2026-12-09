(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "lib/mlkem_native_image.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

(* Each wrapper calls the scalar decoder once per polynomial, restoring
   the incoming stack before its last jump. The instruction numbers in
   calls are relative to the beginning of the wrapper. *)
let mldsa_unpack_eta_vec name entry target stride model scalar saved calls =
  let lanes=length calls and n=mk_small_numeral in
  let at=vsubst[n entry,`entry:num`;n(1024*lanes),`dstbytes:num`;n(256*lanes),`coeffs:num`;
    n(stride*lanes),`srcbytes:num`;n stride,`stride:num`;
    fst(strip_comb(lhs(concl(SPEC_ALL model)))),`decoder:(num->byte)->num->int32`] in
  prove
 (at `!pc d a sp ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 d /\ aligned 4 ra /\
     nonoverlapping (d,dstbytes) (word_sub sp (word 16),16) /\
     ALLPAIRS nonoverlapping [d,dstbytes;word_sub sp (word 16),16] [a,srcbytes;word pc,libmldsa_size]
     ==> ?delta. !e x mc mf mr.
       ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [d;a] s /\
             (!j. j<srcbytes ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
        (\s. read PC s = ra /\
             (!j. j<coeffs ==> read(memory :> bytes32(word_add d (word(4*j)))) s =
                           mld_polyvec_unpack stride decoder x j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [a,srcbytes;d,dstbytes;word_sub sp (word 16),16]
                                      [d,dstbytes;word_sub sp (word 16),16])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(d,dstbytes);memory :> bytes(word_sub sp (word 16),16)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+4*last calls) in
  let offset r k = list_mk_icomb "word_add" [r;mk_comb(`word:num->int32`,n k)] in
  let callee j next =
    let input = offset `a:int32` (stride*j) and output = offset `d:int32` (1024*j) in
    let state = mk_var("s" ^ string_of_int(next-1),`:riscvstate`) in
    let xs = if j=0 then `x:num->byte` else vsubst [n(stride*j),`k:num`] `\i:num. (x:num->byte)(k+i)` in
    let view = vsubst [n stride,`stride:num`;input,`p:int32`;xs,`src_bytes:num->byte`;state,`s:riscvstate`]
      `!i. i<stride ==> read(memory :> bytes8(word_add (p:int32) (word i))) (s:riscvstate) = (src_bytes:num->byte) i` in
    SUBGOAL_THEN (rhs(concl((DEPTH_CONV BETA_CONV THENC REWRITE_CONV[WORD_ADD_0;ADD_CLAUSES]) view))) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      FIRST_ASSUM (fun th ->
        if is_forall(concl th) && rand(lhand(snd(dest_forall(concl th)))) = n(stride*lanes)
        then MATCH_MP_TAC th else failwith "full packed vector") THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MLDSA_SPONGE_CALL_TAC exec "scalar"
      [`read events s`;rhs(concl(REWRITE_CONV[WORD_ADD_0] output));
       rhs(concl(REWRITE_CONV[WORD_ADD_0] input));xs;`pc:num`;`mc:num`;`mf:num`;`mr:num`;`read RA s`] next in
  let rec apply_calls j start = function
    | [] -> ALL_TAC
    | instruction::rest ->
      let step = instruction+j in
      RV32_IMAGE_STEPS_TAC exec (start--(step-1)) THEN
      RV32_JALR_STEP_TAC exec (vsubst[n target,`offset:num`] `word(pc+offset):int32`) step THEN
      callee j (step+1) THEN apply_calls (j+1) (step+2) rest in
  X_CHOOSE_THEN `f:int32->int32->num->int32->(32 address_uarch_event)list`
    (LABEL_TAC "scalar") scalar THEN
  MAP_EVERY X_GEN_TAC [`pc:num`;`d:int32`;`a:int32`] THEN WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;
    WORD_RULE `word_sub (word_add base (word 16)) (word 16):int32 = base`] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`mc:num`;`mf:num`;`mr:num`] saved THEN
  apply_calls 0 1 calls THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC (n lanes) POLYVEC_JOIN)) THEN
    REWRITE_TAC[mld_polyvec_unpack;mld_polyvec] THEN
    SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;ARITH_RULE `~(256=0)`;ARITH_RULE `i<256 ==> i DIV 256=0`;MOD_LT;ADD_CLAUSES] THEN
    POLYVEC_CASES_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ETA_AX]) THEN
    ASM_REWRITE_TAC[ETA_AX];
    MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
