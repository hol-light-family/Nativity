(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/full.ml";;
needs "mlkem/riscv/lib/poly_loop.ml";;
needs "lib/layout.ml";;

let RV32_DECOMPRESS_PACKED_CHUNK bytes =
  let at = vsubst [mk_small_numeral bytes,`len:num`;mk_small_numeral(8*bytes),`bits:num`] in
  prove (at `!k a n (s:riscvstate) j.
    read(memory :> bytes(a,len*k)) s = n /\ j<k ==>
    read(memory :> bytes(word_add a (word(len*j)),len)) s = (n DIV 2 EXP (bits*j)) MOD 2 EXP bits`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE(at `bits*j = 8*len*j`);
                ARITH_RULE(at `bits = 8*len`);READ_BYTES_DIV;READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_DECOMPRESS_FIELD_SLICE bits lanes =
  let at = vsubst [mk_small_numeral bits,`bits:num`;mk_small_numeral(lanes*bits),`span:num`;
                   mk_small_numeral lanes,`lanes:num`] in
  prove (at `!n k i. i<lanes ==>
    ((n DIV 2 EXP k) MOD 2 EXP span DIV 2 EXP (bits*i)) MOD 2 EXP bits =
    (n DIV 2 EXP (k+bits*i)) MOD 2 EXP bits`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIV_MOD_EXP_LOW;ARITH_RULE(at `i<lanes ==> bits*i+bits <= span`)] THEN
    REWRITE_TAC[EXP_ADD; DIV_DIV]);;

(* Each loop iteration decodes an integral number of packed little-endian
   bytes. The 4-bit routine reads its input byte once for each nibble.
   The 11-bit routine spills S0 while assembling the wider bit fields. *)

let rv32_decompress_loop bits =
  let name = if bits=1 then "mlkem_poly_frommsg" else
    "mlkem_poly_decompress_d" ^ string_of_int bits in
  let entry = layout name in
  let lanes,stride,first,branch = match bits with
    | 1 -> 8,1,0x08,0xf0
    | 4 -> 2,1,0x10,0x48
    | 5 -> 8,5,0x14,0x108
    | 10 -> 4,5,0x14,0xa8
    | 11 -> 8,11,0x1c,0x158
    | _ -> failwith "rv32_decompress_loop" in
  lanes,stride,entry+first,entry+branch;;

let rv32_decompress_terms bits =
  let lanes,stride,head,branch = rv32_decompress_loop bits in
  let args = ["bits",bits; "lanes",lanes; "stride",stride; "groups",256/lanes;
              "head",head; "branch",branch; "after",branch+4; "packed",32*bits;
              "fields",1 lsl bits; "rounding",1 lsl (bits-1);
              "bias",stride/2; "advance",2*lanes] in
  vsubst (map (fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`)) args);;

let rv32_decompress_cursor bits =
  if bits=1 then
    `read A0 s = word_add r (word(16*i+8)) /\ read A1 s = word_add a (word i) /\
     read A2 s = word_add a (word 32)`
  else if bits=4 then
    `read A0 s = word_add r (word 514) /\ read A1 s = word_add a (word i) /\
     read A2 s = word_add r (word(4*i+2))`
  else
    `read A0 s = word_add r (word(advance*i+lanes)) /\
     read A1 s = word_add a (word(packed+bias)) /\
     read A2 s = word_add a (word(stride*i+bias))`;;

let rv32_decompress_iteration bits =
  let at = rv32_decompress_terms bits and lanes,stride,_,_ = rv32_decompress_loop bits in
  let load k = vsubst [mk_small_numeral k,`offset:num`]
    `EventLoad(word_add a (word(stride*i+offset)):int32,1)`
  and store k = vsubst [mk_small_numeral(2*k),`offset:num`]
    `EventStore(word_add r (word(advance*i+offset)):int32,2)` in
  let events = if bits=1 || bits=4 then flat(map (fun j -> [load 0;store j]) (0--(lanes-1))) else
    map load (if bits=10 then [4;3;0;1;2] else 0--(stride-1)) @ map store (0--(lanes-1)) in
  let jump = `EventJump(word(pc+branch),word(if i+1<groups then pc+head else pc+after):int32,(i+1<groups))` in
  let term = at(list_mk_abs([`a:int32`;`r:int32`;`pc:num`;`i:num`],mk_list(jump::rev events,type_of jump))) in
  let name = "rv32_decompress_d" ^ string_of_int bits ^ "_events" in
  new_definition(mk_eq(mk_var(name,type_of term),term));;

let rv32_decompress_invariant bits ev =
  let at = rv32_decompress_terms bits in
  let coeff = `!j. j < lanes*i ==> read(memory :> bytes16(word_add r (word(2*j)))) s =
                 word((3329 * (n DIV 2 EXP (bits*j)) MOD fields + rounding) DIV fields)` in
  let trace = vsubst [lhs(concl ev),`f:int32->int32->num->num->(32 address_uarch_event)list`]
    `read events s = APPEND (ENUMERATEL i (f (a:int32) (r:int32) (pc:num))) e` in
  at(list_mk_abs([`i:num`;`s:riscvstate`],list_mk_conj
    [rv32_decompress_cursor bits;
     (if bits=1 then `read (memory :> bytes(a,packed)) s = n` else
      `read A3 s = word 3329 /\ read (memory :> bytes(a,packed)) s = n`);
     coeff;trace]));;

let rv32_decompress_image_loop_stmt segment bits ev =
  let at = rv32_decompress_terms bits and inv = rv32_decompress_invariant bits ev in
  let init = rhs(concl((TOP_DEPTH_CONV BETA_CONV THENC
    REWRITE_CONV[MULT_CLAUSES; ADD_CLAUSES; LT; ENUMERATEL; APPEND; WORD_ADD_0] THENC
    NUM_REDUCE_CONV)(list_mk_comb(inv,[`0`;`s:riscvstate`])))) in
  let clobber = if bits=1 then `MAYCHANGE [PC;A0;A1;A3;A4]`
                 else if bits=11 then `MAYCHANGE [PC;A0;A1;A2;A4;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6;S0]`
                 else `MAYCHANGE [PC;A0;A1;A2;A4;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6]` in
  let pre = mk_abs(`s:riscvstate`,list_mk_conj
    [(vsubst [segment,`segment:byte list`]
       `aligned_bytes_loaded s (word(pc+load1)) (segment:byte list)`);
     `read PC s = word(pc+head)`;init]) in
  let body = at(vsubst [pre,`pre:riscvstate->bool`;clobber,`regs:riscvstate->riscvstate->bool`;
             lhs(concl ev),`f:int32->int32->num->num->(32 address_uarch_event)list`]
  `aligned 2 r /\ ALL (nonoverlapping (r,512)) [a,packed;word(pc+load1),load1_size]
     ==> ensures riscv
      pre
      (\s. read PC s = word(pc+after) /\
           (!j. j < 256 ==> read(memory :> bytes16(word_add r (word(2*j)))) s =
             word((3329 * (n DIV 2 EXP (bits*j)) MOD fields + rounding) DIV fields)) /\
           read events s = APPEND (ENUMERATEL groups (f a r pc)) e)
      (regs ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(r,512)])`) in
  list_mk_forall([`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;`n:num`;`pc:num`],body);;

let RV32_DECOMPRESS_BRANCH bits =
  let lanes,stride,_,_ = rv32_decompress_loop bits in
  if bits=4 then RV32_STRIDE_BRANCH_RULE 128 4 2 else
  RV32_STRIDE_BRANCH_RULE (256/lanes) stride (stride/2);;

(* ARITH_TAC removes each DIV and MOD in its input with a case split, and
   the assumptions about the loaded bytes have the form
   word((n DIV 2 EXP k) MOD 256). The bounds below therefore use only the
   assumptions that they need: i < groups for the byte offsets, and the
   two bounds on j for the lanes of an iteration. *)

let RV32_DECOMPRESS_LOOP_TAC bits ev exec =
  let at = rv32_decompress_terms bits and lanes,stride,head,branch = rv32_decompress_loop bits in
  let step_count = (branch-head)/4+1 in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC (at `groups:num`) (at `pc+head:num`) (at `pc+after:num`)
    (rv32_decompress_invariant bits ev) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; ENUMERATEL; APPEND; LT; WORD_ADD_0] THEN
    TRY(CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0";
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THEN ASM_SIMP_TAC[] THEN TRY SUBSUMED_ID_MAYCHANGE_TAC] THEN
  SUBGOAL_THEN (at (if bits=4 then `aligned 2 (word_add r (word(4*i+2)):int32)` else
                    `aligned 2 (word_add r (word(advance*i+lanes)):int32)`)) ASSUME_TAC THENL
   [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MAP_EVERY (fun j ->
    let idx = if stride=1 then `i:num` else if j=0 then at `stride*i:num` else
      at(vsubst [mk_small_numeral j,`n:num`] `stride*i+n:num`) in
    MP_TAC(SPECL [`a:int32`;at `packed:num`;`n:num`;idx;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC(at `i < groups`) THEN ARITH_TAC;
      DISCH_TAC]) (0--(stride-1)) THEN
  RV32_IMAGE_STEPS_TAC exec (1--step_count) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES] (RV32_DECOMPRESS_BRANCH bits)];;

let RV32_DECOMPRESS_ROUND bits =
  let at = rv32_decompress_terms bits in
  prove (at `!v. v < fields ==>
         word_zx(word_ushr (word_add (word_mul (word v) (word 3329)) (word rounding):int32) bits):int16 =
         word((3329*v+rounding) DIV fields)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_MUL; GSYM WORD_ADD; word_ushr] THEN
    SIMP_TAC[WORD_ZX_WORD_SIMPLE; DIMINDEX_16; DIMINDEX_32; ARITH; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE(at `v < fields ==> v*3329+rounding < 4294967296`); MULT_SYM]);;

let RV32_DECOMPRESS_CASES_TAC bits =
  let at = rv32_decompress_terms bits and lanes,_,_,_ = rv32_decompress_loop bits in
  let values = map (fun j -> if j=0 then at `lanes*i:num` else
    at(vsubst [mk_small_numeral j,`k:num`] `lanes*i+k:num`)) (0--(lanes-1)) in
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC(at `j < lanes*i`) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_disj (map (fun t -> mk_eq(`j:num`,t)) values))
    MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (free_in `j:num` o concl))) THEN
    ARITH_TAC;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[];;

let RV32_FORALL_BYTE = prove
 (`!P. (!b:byte. P b) <=> !n. n<256 ==> P(word n)`,
  GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC THEN X_GEN_TAC `b:byte` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `val(b:byte)`) THEN REWRITE_TAC[WORD_VAL] THEN
    DISCH_THEN MATCH_MP_TAC THEN MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC]);;

let RV32_DECOMPRESS_FIELDS_TAC bits =
  let lanes,stride,_,_ = rv32_decompress_loop bits in
  let dim = mk_finty(Num.num_of_int (8*stride)) in
  let field offset width outdim =
    let th = SPECL [`m:num`;mk_small_numeral offset;mk_small_numeral width]
      (INST_TYPE [dim,`:N`;mk_finty(Num.num_of_int outdim),`:M`] WORD_SUBWORD_WORD) in
    GSYM (REWRITE_RULE[DIV_1] (CONV_RULE(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) th)) in
  let subwords = map (fun j -> field (8*j) 8 8) (0--(stride-1)) @
                 map (fun j -> field (bits*j) bits 32) (0--(lanes-1)) in
  let base = vsubst [mk_small_numeral(8*stride),`k:num`] `n DIV 2 EXP (k*i)` in
  let block = mk_comb(inst[dim,`:N`] `word:num->N word`,`m:num`) in
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN SPEC_TAC(base,`m:num`) THEN GEN_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC subwords THEN
  SPEC_TAC(block,mk_var("block",type_of block)) THEN
  (if bits=1 then REWRITE_TAC[RV32_FORALL_BYTE] THEN CONV_TAC EXPAND_CASES_CONV THEN
     CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) else BITBLAST_TAC);;
let RV32_DECOMPRESS_FINISH_TAC bits ev =
  CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  CONJ_TAC THENL
   [RV32_DECOMPRESS_CASES_TAC bits THEN
    SIMP_TAC[GSYM(RV32_DECOMPRESS_ROUND bits); MOD_LT_EQ; ARITH_EQ] THEN
    REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN RV32_DECOMPRESS_FIELDS_TAC bits;
    REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
    CONV_TAC(ONCE_DEPTH_CONV RV32_OFFSET_CONV) THEN
    REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; ev; APPEND; MULT_CLAUSES; ADD_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]];;

let RV32_DECOMPRESS_BOUNDS bits ev =
  let at = rv32_decompress_terms bits in
  prove (at(vsubst [lhs(concl ev),`f:int32->int32->num->num->(32 address_uarch_event)list`]
    `!(a:int32) (r:int32) (pc:num). memaccess_inbounds (ENUMERATEL groups (f a r pc)) [a,packed;r,512] [r,512]`),
    REPEAT GEN_TAC THEN MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ev] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let RV32_DECOMPRESS_IMAGE_FULL_TAC segment loaded bits exec ev loop =
  let at = rv32_decompress_terms bits and _,_,head,branch = rv32_decompress_loop bits in
  let entry = layout (if bits=1 then "mlkem_poly_frommsg" else "mlkem_poly_decompress_d" ^ string_of_int bits) in
  let first = (head-entry)/4 and spills = bits=11 in
  let state = mk_var("s" ^ string_of_int first,`:riscvstate`) in
  let parts = if spills then
    `CONS (EventJump(word(pc+ret),ra:int32,T)) (CONS (EventLoad(word_add sp (word 12):int32,4))
      (APPEND body [EventStore(word_add sp (word 12):int32,4)]))` else
    `CONS (EventJump(word(pc+ret),ra:int32,T)) body` in
  let body = list_mk_comb(`ENUMERATEL:num->(num->(32 address_uarch_event)list)->(32 address_uarch_event)list`,
    [at `groups:num`;list_mk_comb(lhs(concl ev),[`a:int32`;`r:int32`;`pc:num`])]) in
  let trace = list_mk_abs([`a:int32`;`r:int32`;`pc:num`] @ (if spills then [`sp:int32`] else []) @ [`ra:int32`],
    vsubst [mk_small_numeral(branch+(if spills then 12 else 4)),`ret:num`;body,`body:(32 address_uarch_event)list`] parts) in
  EXISTS_TAC trace THEN MAP_EVERY X_GEN_TAC
   [`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;`n:num`;`pc:num`;
    `addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] THEN
  (if spills then WORD_FORALL_OFFSET_TAC 16 THEN X_GEN_TAC `sp:int32` else ALL_TAC) THEN X_GEN_TAC `ra:int32` THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (if spills then ENSURES_EXISTING_PRESERVED_TAC `SP` THEN ENSURES_PRESERVED_TAC "initial_s0" `S0` else ALL_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (vsubst [segment,`segment:byte list`]
       `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
                         loaded) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
    MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--first) THEN
  MP_TAC(SPECL [vsubst [state,`s:riscvstate`] `read events s`;`r:int32`;`a:int32`;`n:num`;`pc:num`] loop) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; WORD_ADD] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(first+1)) THEN
  RV32_IMAGE_STEPS_TAC exec ((first+2)--(first+(if spills then 4 else 2))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1(conjuncts body)))) THEN
  REWRITE_TAC[APPEND; GSYM APPEND_ASSOC] THEN
  ASSUME_TAC(SPECL [`a:int32`;`r:int32`;`pc:num`] (RV32_DECOMPRESS_BOUNDS bits ev)) THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC;;
