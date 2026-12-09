(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/steps.ml";;
needs "riscv/proofs/consttime.ml";;

(* Algebra used by the modulus check and its byte comparison. *)

let CHECKPK_BYTES16_LIST_STMT =
  `!a n (f:num->int16) s:riscvstate.
        (!i. i < n
             ==> read (memory :> bytes16(word_add a (word(2 * i)))) s = f i)
        ==> read (memory :> bytes(a,2 * n)) s =
            num_of_wordlist(list_of_seq f n)`;;

let CHECKPK_BYTES16_LIST = prove
 (CHECKPK_BYTES16_LIST_STMT,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL;
                list_of_seq; num_of_wordlist];
    REPEAT STRIP_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC n = 2 * n + 2`; READ_COMPONENT_COMPOSE;
              READ_BYTES_COMBINE; list_of_seq] THEN
  REWRITE_TAC[NUM_OF_WORDLIST_APPEND; LENGTH_LIST_OF_SEQ;
              NUM_OF_WORDLIST_SING; DIMINDEX_16] THEN
  BINOP_TAC THENL
   [REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `8 * 2 * n = 16 * n`] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[BYTES16_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES;
                DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let CHECKPK_IVAL_WORD_STMT =
  `!f. f < 32768 ==> ival(word f:int16) = &f`;;

let CHECKPK_IVAL_WORD = prove
 (CHECKPK_IVAL_WORD_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ival; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `f < 32768 ==> f < 65536`]);;

let CHECKPK_REDUCED_STMT =
  `!(x:int16) f.
        f < 2 EXP 12 /\ ival x = ival(word f:int16) rem &3329
        ==> x = word(f MOD 3329)`;;

let CHECKPK_REDUCED = prove
 (CHECKPK_REDUCED_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word f:int16) = &f` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC CHECKPK_IVAL_WORD THEN UNDISCH_TAC `f < 2 EXP 12` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_REM]) THEN
  ONCE_REWRITE_TAC[GSYM IVAL_EQ] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHECKPK_IVAL_WORD THEN
  MP_TAC(SPECL [`f:num`; `3329`] MOD_LT_EQ) THEN ARITH_TAC);;

let CHECKPK_LIST_PROPS_STMT =
  `!(g:num->num) l.
        LENGTH(list_of_seq (\i. word(g i MOD 3329):int16) l) = l /\
        ALL (\x. val x < 4096) (list_of_seq (\i. word(g i MOD 3329):int16) l)`;;

let CHECKPK_LIST_PROPS = prove
 (CHECKPK_LIST_PROPS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ; GSYM ALL_EL] THEN
  SIMP_TAC[LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ; VAL_WORD; DIMINDEX_16] THEN
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`(g:num->num) i`; `3329`] MOD_LT_EQ) THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 3329 ==> x < 65536`] THEN ARITH_TAC);;

let CHECKPK_REENCODE_STMT =
  `!l n. n < 2 EXP (12 * l)
         ==> (n = num_of_wordlist(MAP (word_zx:int16->12 word)
                    (list_of_seq (\i. word(((n DIV 2 EXP (12 * i)) MOD
                                            2 EXP 12) MOD 3329):int16) l)) <=>
              !i. i < l ==> (n DIV 2 EXP (12 * i)) MOD 2 EXP 12 < 3329)`;;

let CHECKPK_REENCODE = prove
 (CHECKPK_REENCODE_STMT,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF] THEN
  SUBGOAL_THEN
   `!x. word_zx(word(x MOD 3329):int16):12 word = word(x MOD 3329)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `x MOD 3329 < 3329`) THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `y < 3329 ==> y < 65536`];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_CONV `dimindex(:12)`; LENGTH_LIST_OF_SEQ]
     (ISPECL [`list_of_seq (\x. word((n DIV 2 EXP (12 * x)) MOD 2 EXP 12 MOD
                                     3329):12 word) l`; `i:num`]
             NUM_OF_WORDLIST_EL)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `n:num`)) THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ; VAL_WORD] THEN
    CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    SPEC_TAC(`(n DIV 2 EXP (12 * i)) MOD 4096`,`d:num`) THEN GEN_TAC THEN
    MP_TAC(ARITH_RULE `d MOD 3329 < 3329`) THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `y < 3329 ==> y < 4096`] THEN MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_CONV `dimindex(:12)`]
    (ISPECL [`l:num`; `n:num`]
      (INST_TYPE [`:12`,`:N`] NUM_OF_WORDLIST_OF_NUM_EQ_SELF))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th] THEN
                       ASSUME_TAC th) THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[LIST_EQ; LENGTH_WORDLIST_OF_NUM; LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  MP_TAC(ISPECL [`wordlist_of_num l n:(12 word)list`; `i:num`]
                EL_NUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_WORDLIST_OF_NUM; DIMINDEX_CONV `dimindex(:12)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT; MOD_MOD_REFL]);;

let CHECKPK_MOD_STEP_STMT =
  `!n m k. n MOD 2 EXP (8 * (k + 1)) = m MOD 2 EXP (8 * (k + 1)) <=>
           n MOD 2 EXP (8 * k) = m MOD 2 EXP (8 * k) /\
           (n DIV 2 EXP (8 * k)) MOD 2 EXP 8 =
           (m DIV 2 EXP (8 * k)) MOD 2 EXP 8`;;

let CHECKPK_MOD_STEP = prove
 (CHECKPK_MOD_STEP_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (k + 1) = 8 * k + 8`; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEXICOGRAPHIC_EQ o lhand o snd) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJ_ACI]);;

let CHECKPK_OR_BYTE = prove
 (`!q:int32 x y:byte.
    (word_and (word_or q (word_xor (word_zx x) (word_zx y))) (word 255) = word 0 <=>
     word_and q (word 255) = word 0 /\ x = y)`, BITBLAST_TAC);;

let CHECKPK_BRANCH = prove
 (`!i k (buf:int32). i < k /\ k < 2 EXP 32 ==>
    (~(word_add (word_add buf (word i)) (word 1) = word_add buf (word k))
      <=> i + 1 < k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add b (word i)) (word 1):int32 = word_add b (word (i+1))`] THEN
  REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ] THEN
  ASM_SIMP_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; MOD_LT;
     ARITH_RULE `i < k /\ k < 2 EXP 32 ==> i + 1 < 2 EXP 32`] THEN ASM_ARITH_TAC);;

let checkpk_compare_events = new_definition
 `checkpk_compare_events (pk:int32) (buf:int32) loop branch tail k i =
   [EventJump (word(branch), word(if i + 1 < k then loop else tail),
               (i + 1 < k));
    EventLoad (word_add buf (word i),1); EventLoad (word_add pk (word i),1)]`;;
let CHECKPK_COMPARE_INBOUNDS = prove
 (`!i k pk buf loop branch tail. i <= k ==>
    memaccess_inbounds (ENUMERATEL i (checkpk_compare_events pk buf loop branch tail k)) [pk,k; buf,k] []`,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN
  CONJ_TAC THENL [REWRITE_TAC[checkpk_compare_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
                 FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* The comparison is emitted with different register allocations after
   inlining. The instruction rule fixes the allocated registers and both
   reductions before stepping the actual code of each image. *)
let CHECK_KEY_COMPARE_REGS_RULE segment secret_key
      (cursor,bufreg,limitreg,tmp1,tmp2,orreg,xorreg,resultreg) exec start =
  let relative n = mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral(start+n)) in
  let registers = [cursor;bufreg;limitreg;tmp1;tmp2;orreg;xorreg;resultreg] in
  let allocated = map2 (fun reg name -> reg,mk_var(name,type_of reg)) registers
    ["cursor";"bufreg";"limitreg";"tmp1";"tmp2";"orreg";"xorreg";"resultreg"] in
  let written = [`PC`;cursor;bufreg;xorreg;orreg;tmp1;tmp2] in
  let written = if mem resultreg written then written else written @ [resultreg] in
  let changes = mk_list(written,type_of cursor) in
  let at = vsubst (allocated @ [changes,mk_var("changes",type_of changes);
    segment,`segment:byte list`; relative 0,`loop:num`; relative 28,`branch:num`;
    relative 32,`tail:num`; relative (if secret_key then 60 else 72),`finish:num`;
    (if secret_key then `word 255:int32` else `word 0xfffffffc:int32`),`mismatch:int32`]) in
  let body = at `
    0 < k /\ k < 2 EXP 32
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
             read PC s = word loop /\ read cursor s = pk /\ read bufreg s = buf /\
             (read orreg s:int32) = word 0 /\ read limitreg s = word_add buf (word k) /\
             read (memory :> bytes(pk,k)) s = n /\ read (memory :> bytes(buf,k)) s = m /\
             read events s = e)
        (\s. read PC s = word finish /\
             read resultreg s = (if n = m then word 0 else (mismatch:int32)) /\
             read events s = APPEND (ENUMERATEL k (checkpk_compare_events pk buf loop branch tail k)) e /\
             memaccess_inbounds (ENUMERATEL k (checkpk_compare_events pk buf loop branch tail k)) [pk,k; buf,k] [])
        (MAYCHANGE (changes:((riscvstate,int32)component)list) ,, MAYCHANGE [events])` in
  let stmt = list_mk_forall
    ([`e:(32 address_uarch_event)list`; `pk:int32`; `buf:int32`; `k:num`;
      `n:num`; `m:num`; `pc:num`],body) in
  prove (stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `k:num` (relative 0) (relative 32)
   (at `\i s. read cursor s = word_add pk (word i) /\ read bufreg s = word_add buf (word i) /\
          read limitreg s = word_add buf (word k) /\ read (memory :> bytes(pk,k)) s = n /\
          read (memory :> bytes(buf,k)) s = m /\
          (word_and (read orreg s:int32) (word 255) = word 0 <=>
           n MOD 2 EXP (8 * i) = m MOD 2 EXP (8 * i)) /\
          read events s = APPEND (ENUMERATEL i (checkpk_compare_events pk buf loop branch tail k)) e`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0; WORD_AND_0; MULT_CLAUSES; EXP; MOD_1; ENUMERATEL; APPEND] THEN
    SUBSUMED_ID_MAYCHANGE_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN GHOST_INTRO_TAC `q:int32` (at `read orreg:riscvstate->int32`) THEN ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (a,v) -> MP_TAC(SPECL [a;`k:num`;v;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
           ASM_REWRITE_TAC[] THEN DISCH_TAC) [`pk:int32`,`n:num`; `buf:int32`,`m:num`] THEN
  RV32_IMAGE_STEPS_TAC exec (1--8) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CHECKPK_BRANCH] THEN
    REPEAT CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; CONV_TAC WORD_RULE; CONV_TAC WORD_RULE; ASM_REWRITE_TAC[ONCE_REWRITE_RULE[WORD_OR_SYM] CHECKPK_OR_BYTE; CHECKPK_MOD_STEP] THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL; EQ_SYM_EQ]; REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; checkpk_compare_events; APPEND] THEN COND_CASES_TAC THEN REWRITE_TAC[]];
    GHOST_INTRO_TAC `q:int32` (at `read orreg:riscvstate->int32`) THEN GHOST_INTRO_TAC `x:int32` (at `read xorreg:riscvstate->int32`) THEN ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `n < 2 EXP (8*k) /\ m < 2 EXP (8*k)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun tm -> UNDISCH_THEN tm (SUBST1_TAC o SYM))
      [`read(memory :> bytes(pk,k)) s0 = n`; `read(memory :> bytes(buf,k)) s0 = m`] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--(if secret_key then 7 else 10)) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[CHECKPK_COMPARE_INBOUNDS; LE_REFL] THEN
    SUBGOAL_THEN `(n:num) = m <=> word_and q (word 255):int32 = word 0` SUBST1_TAC THENL [FIRST_X_ASSUM(MP_TAC o check (is_iff o concl) o check (fun th -> free_in `q:int32` (concl th))) THEN ASM_SIMP_TAC[MOD_LT] THEN MESON_TAC[]; POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[ARITH_RULE `x < 1 <=> x = 0`; VAL_EQ_0] THEN BITBLAST_TAC]]);;

let CHECK_KEY_COMPARE_SEGMENT_RULE segment secret_key =
  let regs = if secret_key then (`A2`,`S2`,`A3`,`A4`,`A5`,`A1`,`A0`,`A0`)
             else (`S1`,`S2`,`A2`,`A3`,`A4`,`A1`,`A0`,`S1`) in
  CHECK_KEY_COMPARE_REGS_RULE segment secret_key regs;;
