(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/keccak_xor.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/full.ml";;

let RV32_KECCAK_EXTRACT_BRANCH = prove
 (`!d:int32 i len. i < len /\ len <= 200 ==>
    (~(word_add (word_add d (word i)) (word 1) = word_add d (word len))
     <=> i+1 < len)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < len /\ len <= 200 ==> i+1 < 2 EXP 32`;
              ARITH_RULE `len <= 200 ==> len < 2 EXP 32`] THEN ASM_ARITH_TAC);;

let RV32_LBU_SB = prove (`!x:byte. word_zx (word_zx x:int32):byte = x`, BITBLAST_TAC);;

let rv32_rej_extract_events = new_definition
 `rv32_rej_extract_events (a:int32) (d:int32) len pc start i =
    [EventJump(word(pc+(start+16)),word(if i+1<len then pc+start else pc+(start+20)),(i+1<len));
     EventStore(word_add d (word i),1);EventLoad(word_add a (word i),1)]`;;

(* Each loop copies the low len bytes of one state. The registers and
   branch sites differ across the four inline copies. *)
let rv32_keccak_x4_extract_loop_rule segment exec (start,src,dst,stop,tmp) =
  let at = vsubst [segment,`segment:byte list`;mk_small_numeral start,`start:num`;mk_small_numeral(start+20),`exit:num`;
    src,`src:(riscvstate,int32)component`;dst,`dst:(riscvstate,int32)component`;
    stop,`last:(riscvstate,int32)component`;tmp,`tmp:(riscvstate,int32)component`] in
  let stmt = at `!e (a:int32) d (S:1600 word) len pc.
    0<len /\ len<=200 /\ nonoverlapping (d,len) (a,200) /\
    nonoverlapping (d,len) (word(pc+load1),load1_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) segment /\
            read PC s = word(pc+start) /\ read src s = a /\ read dst s = d /\
            read last s = word_add d (word len) /\ read(memory :> bytes(a,200)) s = val S /\ read events s = e)
       (\s. read PC s = word(pc+exit) /\
            read(memory :> bytes(d,len)) s = val S MOD 2 EXP (8*len) /\
            read events s = APPEND (ENUMERATEL len (rv32_rej_extract_events a d len pc start)) e /\
            memaccess_inbounds (ENUMERATEL len (rv32_rej_extract_events a d len pc start)) [a,len] [d,len])
       (MAYCHANGE [PC;src;dst;tmp] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,len)])` in
  let inv = at `\i s. read src s = word_add a (word i) /\ read dst s = word_add d (word i) /\
             read last s = word_add d (word len) /\ read(memory :> bytes(a,200)) s = val(S:1600 word) /\
             read(memory :> bytes(d,i)) s = val S MOD 2 EXP (8*i) /\
             read events s = APPEND (ENUMERATEL i (rv32_rej_extract_events a d len pc start)) e` in
  prove(stmt,REPEAT STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `len:num` (at `pc+start`) (at `pc+exit`) inv THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0;MULT_CLAUSES;EXP;MOD_1;READ_COMPONENT_COMPOSE;
                                               READ_BYTES_TRIVIAL;ENUMERATEL;APPEND];SUBSUMED_ID_MAYCHANGE_TAC];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL[`a:int32`;`200`;`val(S:1600 word)`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RV32_KECCAK_EXTRACT_BRANCH] THEN
      REPEAT CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[]; CONV_TAC WORD_RULE; CONV_TAC WORD_RULE;
        REWRITE_TAC[READ_MEMORY_BYTES_SNOC] THEN ASM_REWRITE_TAC[RV32_LBU_SB] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_8; ARITH_RULE `2 EXP 8=256`; MOD_MOD_REFL;
                    LEFT_ADD_DISTRIB; EXP_ADD; MULT_CLAUSES; MOD_MULT_MOD] THEN ARITH_TAC;
        REWRITE_TAC[ENUMERATEL_ADD1;rv32_rej_extract_events;GSYM APPEND_ASSOC;APPEND] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN COND_CASES_TAC THEN REWRITE_TAC[]];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[rv32_rej_extract_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let rv32_rej_xor_events = new_definition
 `rv32_rej_xor_events (a:int32) (d:int32) off len pc start i =
    [EventJump(word(pc+(start+24)),word(if i+1<len then pc+start else pc+(start+28)),(i+1<len));
     EventStore(word_add a (word(off+i)),1);EventLoad(word_add a (word(off+i)),1);EventLoad(word_add d (word i),1)]`;;

let rv32_keccak_x4_xor_loop_rule segment exec (start,buf,src,stop,t1,t2) =
  let at = vsubst [segment,`segment:byte list`;mk_small_numeral start,`start:num`;mk_small_numeral(start+28),`exit:num`;
    buf,`buf:(riscvstate,int32)component`;src,`src:(riscvstate,int32)component`;
    stop,`last:(riscvstate,int32)component`;t1,`t1:(riscvstate,int32)component`;
    t2,`t2:(riscvstate,int32)component`] in
  let stmt = at `!e (a:int32) d (S:1600 word) m off len pc.
    0<len /\ off+len<=200 /\ nonoverlapping (word_add a (word off),len) (d,len) /\
    nonoverlapping (word_add a (word off),len) (word(pc+load1),load1_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) segment /\
            read PC s = word(pc+start) /\ read src s = d /\ read buf s = word_add a (word off) /\
            read last s = word_add a (word(off+len)) /\ read(memory :> bytes(a,200)) s = val S /\
            read(memory :> bytes(d,len)) s = m /\ read events s = e)
       (\s. read PC s = word(pc+exit) /\
            read(memory :> bytes(a,200)) s = val(word_xor S (word(2 EXP (8*off)*m))) /\
            read events s = APPEND (ENUMERATEL len (rv32_rej_xor_events a d off len pc start)) e /\
            memaccess_inbounds (ENUMERATEL len (rv32_rej_xor_events a d off len pc start))
                               [d,len;word_add a (word off),len] [word_add a (word off),len])
       (MAYCHANGE [PC;src;buf;t1;t2] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add a (word off),len)])` in
  let inv = at `\i s. read src s = word_add d (word i) /\ read buf s = word_add a (word(off+i)) /\
      read last s = word_add a (word(off+len)) /\ read(memory :> bytes(d,len)) s = m /\
      read(memory :> bytes(a,off+i)) s = val(word_xor (S:1600 word) (word(2 EXP (8*off)*m))) MOD 2 EXP (8*(off+i)) /\
      read(memory :> bytes(word_add a (word(off+i)),200-(off+i))) s = val S DIV 2 EXP (8*(off+i)) /\
      read events s = APPEND (ENUMERATEL i (rv32_rej_xor_events a d off len pc start)) e` in
  prove(stmt,REPEAT STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `len:num` (at `pc+start`) (at `pc+exit`) inv THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL [`a:int32`;`S:1600 word`;`m:num`;`off:num`;`s0:riscvstate`] RV32_XOR_START) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[WORD_ADD_0;ADD_CLAUSES;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+i:num`;`s0:riscvstate`] RV32_XOR_LOAD8) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC] THEN
      MP_TAC(SPECL [`d:int32`;`len:num`;`m:num`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+(i+1):num`;`s0:riscvstate`] RV32_XOR_REST) THEN
      ASM_REWRITE_TAC[ARITH_RULE `off+i<=off+(i+1)`] THEN DISCH_TAC THEN
      RV32_IMAGE_STEPS_TAC exec (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RV32_XOR_BRANCH] THEN
      REPEAT CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[];CONV_TAC WORD_RULE;CONV_TAC WORD_RULE;RV32_XOR_EXTEND_TAC;
        REWRITE_TAC[ENUMERATEL_ADD1;rv32_rej_xor_events;GSYM APPEND_ASSOC;APPEND] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN COND_CASES_TAC THEN REWRITE_TAC[]];
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SPECL[`a:int32`;`d:int32`;`S:1600 word`;`m:num`;`off:num`;`len:num`;`s0:riscvstate`]
                      RV32_XOR_FINAL) THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[rv32_rej_xor_events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]]);;

(* The sampler extracts a prefix of each state. Absorption also needs
   one-byte XORs at offsets 34 and 167, with the same source in all lanes. *)
let rv32_keccak_x4_bytes_rule ?(entry_test=true) segment exec loops start ret name xor =
  let map4 f = map f (0--3) in
  let pc n = vsubst[mk_small_numeral n,`n:num`] `word(pc+n):int32` in
  let lane j = if j=0 then `a:int32` else vsubst[mk_small_numeral(200*j),`n:num`] `word_add a (word n):int32` in
  let ptr j = mk_var("d"^string_of_int j,`:int32`) in
  let x j = mk_comb(`x:num->1600 word`,mk_small_numeral j) and m j = mk_comb(`m:num->num`,mk_small_numeral j) in
  let data j = vsubst[lane j,`p:int32`;ptr j,`d:int32`;x j,`S:1600 word`;m j,`v:num`] in
  let indata = map4(fun j -> data j `read(memory :> bytes(p,200)) s = val(S:1600 word)`) @
               (if xor then map4(fun j -> data j `read(memory :> bytes(d,len)) s = v`) else []) in
  let output = map4(fun j -> data j (if xor then
        `read(memory :> bytes(p,200)) s = val(word_xor (S:1600 word) (word(2 EXP (8*off)*v)))`
        else `read(memory :> bytes(d,len)) s = val(S:1600 word) MOD 2 EXP (8*len)`)) in
  let dlist = mk_list(map4(fun j->mk_pair(ptr j,`len:num`)),`:int32#num`) in
  let writes = if xor then `[a:int32,800]` else dlist in
  let reads = mk_cons `(a:int32),800` dlist in
  let args = mk_list(`a:int32`::map4 ptr @ [if xor then `word off:int32` else `word 0:int32`;`word len:int32`],`:int32`) in
  let at = vsubst[segment,`segment:byte list`;dlist,`ds:(int32#num)list`;writes,`writes:(int32#num)list`;
                  reads,`reads:(int32#num)list`;args,`args:int32 list`] in
  let req = mk_conj(`aligned 4 (ra:int32) /\ 0<len`,
      if xor then at `off+len<=200 /\ ALL (nonoverlapping ((a:int32),800)) (CONS (word(pc+load1),load1_size) ds)`
      else at `len<=200 /\ PAIRWISE nonoverlapping ds /\ ALLPAIRS nonoverlapping ds [(a:int32),800;word(pc+load1),load1_size]`) in
  let cs = map4(fun j -> SPECL ([`e:(32 address_uarch_event)list`;lane j;ptr j;x j] @
     (if xor then [m j;`off:num`] else []) @ [`len:num`;`pc:num`]) (el j loops)) in
  let event th =
    let post = body(rand(rator(snd(dest_imp(concl th))))) in lhand(rhs(el 2 (conjuncts post))) in
  let jumps = vsubst[pc start,`entry:int32`;pc(start+4),`next:int32`;pc ret,`last:int32`] in
  let entry_events = if entry_test then jumps `[EventJump(entry:int32,next,F)]`
                     else `[]:(32 address_uarch_event)list` in
  let tr = itlist(fun a b->list_mk_icomb "APPEND" [a;b]) (rev(map event cs)) entry_events in
  let tr = mk_cons (jumps `EventJump(last:int32,ra,T)`) tr in
  let public = [`a:int32`] @ map4 ptr @ (if xor then [`off:num`] else []) @ [`len:num`;`pc:num`;`ra:int32`] in
  let ty = itlist mk_fun_ty (map type_of public) (type_of tr) in
  let fn = try mk_mconst(name,ty) with Failure _ -> mk_var(name,ty) in
  let events = new_definition(mk_eq(list_mk_comb(fn,public),tr)) in
  let tr = lhs(concl(SPEC_ALL events)) in
  let post = mk_abs(`s:riscvstate`,list_mk_conj(`read PC s=ra`::output @
    [vsubst[tr,`tr:(32 address_uarch_event)list`](at `read events s = APPEND tr e /\ memaccess_inbounds tr reads writes`)])) in
  let pre = mk_abs(`s:riscvstate`,list_mk_conj(
    [at `aligned_bytes_loaded s (word(pc+load1)) segment`;
     mk_eq(`read PC s`,pc start);`read RA s=ra`;at `C_ARGUMENTS args s`;`read events s=e`] @ indata)) in
  let w = if xor then [`memory :> bytes(a:int32,800)`] else map4(fun j -> data j `memory :> bytes(d:int32,len)`) in
  let frame = vsubst[mk_list(w,type_of(hd w)),`ws:((riscvstate,num)component)list`]
               `MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (ws:((riscvstate,num)component)list)` in
  let stmt = list_mk_forall([`e:(32 address_uarch_event)list`;`a:int32`] @ map4 ptr @
      [`x:num->1600 word`] @ (if xor then [`m:num->num`;`off:num`] else []) @
      [`len:num`;`pc:num`;`ra:int32`],mk_imp(req,list_mk_icomb "ensures" [`riscv`;pre;post;frame])) in
  let norm = REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0] in
  let call j n =
    let s = mk_var("s"^string_of_int(n-1),`:riscvstate`) in
    FIRST_ASSUM(fun th -> if lhs(concl th) <> mk_comb(`read events`,s) then failwith "events" else
      MP_TAC(INST[rhs(concl th),`e:(32 address_uarch_event)list`] (el j cs))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;ALL_TAC] THEN
    DISCH_THEN(MP_TAC o norm) THEN RULE_ASSUM_TAC norm THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int n) THEN
    TRY (CONV_TAC WORD_RULE) in
  let guard = if entry_test then 1 else 0 in
  let spans = if xor then [3+guard;3;3;3] else [2+guard;3;2;2] in
  let rec run j from = function
    | [] -> RV32_IMAGE_STEPS_TAC exec [from]
    | n::more -> RV32_IMAGE_STEPS_TAC exec (from--(from+n-1)) THEN call j (from+n) THEN run (j+1) (from+n+1) more in
  prove(stmt,REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;
                                              MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(word len:int32=word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_EXP_CONV) THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `len<=200 ==> len<4294967296`;
                   ARITH_RULE `off+len<=200 ==> len<4294967296`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN run 0 1 spans THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[events;GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN
    REPEAT CONJ_TAC THEN FIRST [DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC;MONOTONE_MAYCHANGE_TAC]);;
