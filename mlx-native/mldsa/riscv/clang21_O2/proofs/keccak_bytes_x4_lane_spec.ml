(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

(* Four straight-line copies of the scalar byte loop use different registers.
   Give each loop the frame of its actual writes: the registers retaining the
   other three addresses must cross this loop in the containing function. *)
let mldsa_rv32_x4_byte_lane xor exec entry stateptr bufptr endptr temps =
  let num = mk_small_numeral in
  let steps = if xor then 7 else 5 in
  let stop = entry+4*steps and bias = entry-(if xor then 16 else 12) in
  let iter = if xor then `mldsa_keccak_xor_iter` else `mldsa_keccak_extract_iter` in
  let evs n = list_mk_icomb "ENUMERATEL" [n;list_mk_comb(iter,
    [`a:int32`;`d:int32`;`off:num`;`len:num`;vsubst[num bias,`b:num`] `pc+b:num`])] in
  let waddr = if xor then `word_add a (word off):int32` else `d:int32` in
  let endaddr = if xor then `word_add a (word(off+len)):int32` else `word_add d (word len):int32` in
  let bind = vsubst [num entry,`entry:num`;num stop,`stop:num`;
    stateptr,`streg:(riscvstate,int32)component`;bufptr,`breg:(riscvstate,int32)component`;
    endptr,`ereg:(riscvstate,int32)component`;endaddr,`endaddr:int32`;waddr,`waddr:int32`;
    mk_list(`PC`::stateptr::bufptr::temps,`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let input = if xor then `read(memory :> bytes(d,len)) s = m` else `T` in
  let output = if xor then `read(memory :> bytes(a,200)) s = val(word_xor (S:1600 word) (word(2 EXP (8*off)*m)))`
    else `read(memory :> bytes(d,len)) s = val(S:1600 word) DIV 2 EXP (8*off) MOD 2 EXP (8*len)` in
  let reads = `[word_add a (word off),len;d:int32,len]:(int32#num)list` in
  let s = `s:riscvstate` in
  let body = bind(vsubst [mk_abs(s,input),`INPUT:riscvstate->bool`;mk_abs(s,output),`OUTPUT:riscvstate->bool`;
                           evs `len:num`,`hist:(32 address_uarch_event)list`;reads,`ranges:(int32#num)list`]
   `0<len /\ off+len<=200 /\ nonoverlapping (d,len) (a,200) /\ nonoverlapping (waddr,len) (word pc,libmldsa_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+entry) /\ read streg s = word_add (a:int32) (word off) /\ read breg s = d /\
            read ereg s = (endaddr:int32) /\ INPUT s /\ read(memory :> bytes(a,200)) s = val(S:1600 word) /\ read events s = e)
       (\s. read PC s = word(pc+stop) /\ OUTPUT s /\ read events s = APPEND hist e /\
            memaccess_inbounds hist ranges [waddr,len])
       (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(waddr,len)])`) in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`a:int32`;`d:int32`; `off:num`;`len:num`;`S:1600 word`] @
    (if xor then [`m:num`] else []) @ [`pc:num`],body) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open four-lane byte statement" in
  let contents = if xor then
    `read(memory :> bytes(d,len)) s = m /\ read(memory :> bytes(a,off+i)) s =
       val(word_xor (S:1600 word) (word(2 EXP (8*off)*m))) MOD 2 EXP (8*(off+i)) /\
     read(memory :> bytes(word_add a (word(off+i)),200-(off+i))) s = val S DIV 2 EXP (8*(off+i))` else
    `read(memory :> bytes(a,200)) s = val(S:1600 word) /\
     read(memory :> bytes(d,i)) s = val S DIV 2 EXP (8*off) MOD 2 EXP (8*i)` in
  let inv = list_mk_abs([`i:num`;s],bind(vsubst [contents,`P:bool`;evs `i:num`,`hist:(32 address_uarch_event)list`]
    `read streg s = word_add (a:int32) (word(off+i)) /\ read breg s = word_add (d:int32) (word i) /\
     read ereg s = (endaddr:int32) /\ P /\ read events s = APPEND hist e`)) in
  let source = MP_TAC(SPECL [`d:int32`;`len:num`;`m:num`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let addrnorm = CONV_TAC(DEPTH_CONV NUM_ADD_CONV) in
  let ctr = if xor then RV32_XOR_BRANCH else MLDSA_EXTRACT_BRANCH in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `len<=200` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC `len:num` (bind `pc+entry:num`) (bind `pc+stop:num`) inv THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN
      (if xor then MP_TAC(SPECL [`a:int32`;`S:1600 word`;`m:num`;`off:num`;`s0:riscvstate`] RV32_XOR_START) THEN
          ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] else ALL_TAC) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ENUMERATEL;APPEND;ADD_CLAUSES;WORD_ADD_0;MULT_CLAUSES;EXP;MOD_1;
        READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      (if xor then
          MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+i:num`;`s0:riscvstate`] RV32_XOR_LOAD8) THEN
          ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC] THEN source THEN
          MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+(i+1):num`;`s0:riscvstate`] RV32_XOR_REST) THEN
          ASM_REWRITE_TAC[ARITH_RULE `off+i<=off+(i+1)`] THEN DISCH_TAC
       else MP_TAC(SPECL [`a:int32`;`200`;`val(S:1600 word)`;`off+i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
          ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC]) THEN
      RV32_IMAGE_STEPS_TAC exec (1--steps) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ctr] THEN
      REPEAT CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[];
        CONV_TAC WORD_RULE;CONV_TAC WORD_RULE;
        (if xor then RV32_XOR_EXTEND_TAC else REWRITE_TAC[READ_MEMORY_BYTES_SNOC] THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[MLDSA_LBU_SB;VAL_WORD;DIMINDEX_8;ARITH_RULE `2 EXP 8=256`;MOD_MOD_REFL;
                      LEFT_ADD_DISTRIB;EXP_ADD;MULT_CLAUSES;MOD_MULT_MOD;DIV_DIV] THEN ARITH_TAC);
        REWRITE_TAC[ENUMERATEL_ADD1;mldsa_keccak_xor_iter;mldsa_keccak_extract_iter;GSYM APPEND_ASSOC;APPEND;GSYM ADD_ASSOC] THEN
        addrnorm THEN COND_CASES_TAC THEN REWRITE_TAC[]];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      (if xor then CONJ_TAC THENL
         [MATCH_MP_TAC(SPECL [`a:int32`;`d:int32`;`S:1600 word`;`m:num`;`off:num`;`len:num`;`s0:riscvstate`] RV32_XOR_FINAL) THEN
          ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
      MATCH_MP_TAC (if xor then MLDSA_KECCAK_XOR_INBOUNDS else MLDSA_EXTRACT_INBOUNDS) THEN REWRITE_TAC[LE_REFL]]);;

let MLDSA_X4_EXTRACT_EXEC = MLDSA_SIGNING_EXEC "mldsa_keccakf1600x4_extract_bytes"
  (layout_range "mldsa_keccakf1600x4_extract_bytes");;

let MLDSA_X4_XOR_EXEC = MLDSA_SIGNING_EXEC "mldsa_keccakf1600x4_xor_bytes"
  (layout_range "mldsa_keccakf1600x4_xor_bytes");;

let MLDSA_X4_EXTRACT_LANES  = assuming_proofs (fun () ->
  map (fun (entry,st,buf,stop,tmp) ->
  mldsa_rv32_x4_byte_lane false MLDSA_X4_EXTRACT_EXEC entry st buf stop [tmp])
  [0x4e94,`A7`,`A1`,`T0`,`T1`; 0x4eb4,`A1`,`A2`,`A5`,`A7`;
   0x4ed0,`A1`,`A3`,`A2`,`A5`; 0x4eec,`A0`,`A4`,`A6`,`A1`]);;

let MLDSA_X4_XOR_LANES  = assuming_proofs (fun () ->
  map (fun (entry,st,buf,stop,x,y) ->
  mldsa_rv32_x4_byte_lane true MLDSA_X4_XOR_EXEC entry st buf stop [x;y])
  [0x4f14,`A7`,`A1`,`T0`,`T1`,`T2`; 0x4f3c,`A1`,`A2`,`A7`,`T0`,`T1`;
   0x4f64,`A1`,`A3`,`A2`,`A7`,`T0`; 0x4f8c,`A5`,`A4`,`A6`,`A0`,`A1`]);;
