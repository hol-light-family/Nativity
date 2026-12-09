(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_block_spec.ml";;

let mldsa_rv32_absorb_iteration = new_definition
 `mldsa_rv32_absorb_iteration block loop guard leave rate (ctx:int32) (src:int32) pc (sp:int32) n i :(32 address_uarch_event)list =
   CONS (EventJump(word(pc+guard),word(if i+1<n then pc+loop else pc+leave),(i+1<n)))
        (block ctx (word_add src (word(rate*i)):int32) 0 pc sp)`;;

(* The back edge at +156 repeats while at least one rate block remains.
   The input region is immutable, so its suffix supplies the next block
   even when the original message spans the RV32 address-space boundary. *)
let mldsa_rv32_absorb_loop r entry block =
  let num = mk_small_numeral in
  let loop = entry+112 and guard = entry+156 and leave = entry+160 in
  let bind = vsubst [num r,`rate:num`;num loop,`loop:num`;num guard,`guard:num`;num leave,`leave:num`] in
  let stmt = bind
   `?trace. !e ctx src (S:1600 word) len M pc cp ms rb stackpointer.
      aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ctx /\
      rate<=len /\ len<2 EXP 32 /\ nonoverlapping (ctx,200) (word_sub stackpointer (word 288),288) /\
      ALLPAIRS nonoverlapping [ctx,200;word_sub stackpointer (word 288),288] [src,len;word pc,libmldsa_size]
      ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
            read PC s = word(pc+loop) /\ read SP s = stackpointer /\ read S0 s = word len /\
            read S1 s = ctx /\ read S2 s = src /\ read S3 s = word(rate-1) /\
            read(memory :> wbytes ctx) s = S /\ read(memory :> bytes(src,len)) s = M /\ read events s = e)
       (\s. read PC s = word(pc+leave) /\ read S0 s = word(len-rate*(len DIV rate)) /\
            read S2 s = word_add src (word(rate*(len DIV rate))) /\
            read(memory :> wbytes ctx) s = mld_keccak_absorb_blocks rate S M (len DIV rate) /\
            (?e2. read events s = APPEND e2 e /\ e2 = trace ctx src len pc stackpointer /\
                  memaccess_inbounds e2 [ctx,200;src,len;word_sub stackpointer (word 288),288;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                        [ctx,200;word_sub stackpointer (word 288),288]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S0;S2] ,,
        MAYCHANGE [memory :> bytes(ctx,200);memory :> bytes(word_sub stackpointer (word 288),288)])` in
  let exec = MLDSA_SIGNING_EXEC ("mldsa_absorb_" ^ string_of_int r ^ "_backedge") (guard,guard+4) in
  let blockvar = mk_var("block",type_of(fst(dest_exists(concl block)))) in
  let fn = list_mk_icomb "mldsa_rv32_absorb_iteration" [blockvar;num loop;num guard;num leave;num r] in
  let events stack count i = list_mk_icomb "ENUMERATEL" [i;list_mk_comb(fn,[`ctx:int32`;`src:int32`;`pc:num`;stack;count])] in
  let stack = `word_add sp (word 288):int32` and n = `n:num` and i = `i:num` in
  let inv = vsubst [events stack n i,`hist:(32 address_uarch_event)list`]
    (bind `read SP s = word_add sp (word 288) /\ read S1 s = ctx /\ read S3 s = word(rate-1) /\
      read S0 s = word(len-rate*i) /\ read S2 s = word_add src (word(rate*i)) /\
      read(memory :> bytes(ctx,200)) s = val(mld_keccak_absorb_blocks rate S M i) /\
      read(memory :> bytes(src,len)) s = M /\ read events s = APPEND hist e /\
      memaccess_inbounds hist [ctx,200;src,len;sp,288;word(pc + rodata_mld_KeccakF_RoundConstants),192] [ctx,200;sp,288]`) in
  let arith = bind `n>0 /\ rate*n<=len /\ len<rate*(n+1)` in
  let ptrstep = prove(bind
    `word_add (word_add src (word(rate*i))) (word rate):int32 = word_add src (word(rate*(i+1)))`,
    REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ARITH_RULE `r*i+r=r*(i+1)`]) in
  let rwframe = WORD_RULE `word_sub (word_add sp (word 288)) (word 288):int32 = sp` in
  prove(stmt,
    X_CHOOSE_THEN blockvar (LABEL_TAC "block") block THEN
    EXISTS_TAC(list_mk_abs([`ctx:int32`;`src:int32`;`len:num`;`pc:num`;`stackpointer:int32`],
      events `stackpointer:int32` (bind `len DIV rate`) (bind `len DIV rate`))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ctx:int32`;`src:int32`;`S:1600 word`;
      `len:num`;`M:num`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 288 THEN X_GEN_TAC `sp:int32` THEN
    REWRITE_TAC[KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;rwframe] THEN
    STRIP_TAC THEN ABBREV_TAC (bind `n=len DIV rate`) THEN SUBGOAL_THEN arith STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`len:num`;num r] DIVISION) THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC n (bind `pc+loop:num`) (bind `pc+leave:num`) (list_mk_abs([i;`s:riscvstate`],inv)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL;APPEND;memaccess_inbounds_def;ALL;mld_keccak_absorb_blocks;MULT_CLAUSES;SUB_0;WORD_ADD_0];
      X_GEN_TAC i THEN STRIP_TAC THEN
      SUBGOAL_THEN (bind `rate*i<=len /\ rate<=len-rate*i /\ len-rate*i<2 EXP 32 /\
        (len-rate*i)-rate = len-rate*(i+1) /\ len-rate*(i+1)<2 EXP 32 /\
        (rate-1<len-rate*(i+1) <=> i+1<n)`) (STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THENL
       [ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN (bind `val(word(len-rate*(i+1)):int32)=len-rate*(i+1)`) ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
       [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`]
          MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
      RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
      MP_TAC(SPECL [`s0:riscvstate`;`src:int32`;`len:num`;bind `rate*i`;`M:num`] MLDSA_RV32_ABSORB_PREFIX_TAIL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MLDSA_SIGNING_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "block"
       [`read events s`;`ctx:int32`;bind `word_add src (word(rate*i)):int32`;
        bind `mld_keccak_absorb_blocks rate S M i`;bind `len-rate*i`;bind `M DIV 2 EXP (8*(rate*i))`;
        `pc:num`;`cp:num`;`ms:num`;`rb:num`;stack] 1 THEN
      RULE_ASSUM_TAC(REWRITE_RULE[rwframe;ASSUME(bind `(len-rate*i)-rate=len-rate*(i+1)`)]) THEN
      ASM_CASES_TAC `i+1<n` THEN RV32_IMAGE_STEPS_TAC exec [2] THEN
      RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_absorb_iteration;APPEND;GSYM APPEND_ASSOC;
        ptrstep;REWRITE_RULE[ADD1] (CONJUNCT2 mld_keccak_absorb_blocks)] THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`]]);;

let MLDSA_SHAKE256_ABSORB_REPEAT_LOOP  = assuming_proofs (fun () ->
  mldsa_rv32_absorb_loop 136 (layout "mldsa_shake256_absorb") MLDSA_SHAKE256_ABSORB_REPEAT_BLOCK);;

let MLDSA_SHAKE128_ABSORB_REPEAT_LOOP  = assuming_proofs (fun () ->
  mldsa_rv32_absorb_loop 168 (layout "mldsa_shake128_absorb") MLDSA_SHAKE128_ABSORB_REPEAT_BLOCK);;
