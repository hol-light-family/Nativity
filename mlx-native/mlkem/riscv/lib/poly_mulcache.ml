(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/poly_mulcache_arith.ml";;
needs "mlkem/riscv/lib/montgomery.ml";;
needs "mlkem/riscv/lib/ntt_loop.ml";;
needs "lib/riscv/event_bounds.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/full.ml";;
needs "lib/layout.ml";;

(* The RV loop uses the same Montgomery reduction as the scalar NTT. The
   second product negates z as an int16 before extending it back to int32. *)

let RV32_MULCACHE_MONT = prove
 (`!x z:int32. word_zx(word_ushr
      (word_add (word_mul (word_ishr (word_mul (word_mul z x) (word 0xf3010000)) 16)
                          (word 4294963967)) (word_mul z x)) 16):int16 =
    montred_scalar(word_mul x z)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM RV32_MONT_PRODUCT] THEN
  REWRITE_TAC[WORD_MUL_AC]);;

let RV32_MULCACHE_NEG_ZETA = prove
 (`!z:int16. word_ishr(word_shl(word_sub (word 0) (word_sx z:int32)) 16) 16 =
             word_sx(word_neg z)`, BITBLAST_TAC);;

let rv32_mulcache_at segment =
  let entry = layout "mlkem_poly_mulcache_compute" in
  vsubst [segment,`segment:byte list`;mk_small_numeral(entry+0x20),`head:num`;
          mk_small_numeral(entry+0x7c),`branch:num`;mk_small_numeral(entry+0x80),`retpc:num`];;

let RV32_MULCACHE_PAIR_RULE segment exec =
  let at = rv32_mulcache_at segment in
  prove
 ((at `!e d p t x y (z:int16) stop pc.
     aligned 2 d /\ aligned 2 p /\ aligned 2 t /\
     ALL (nonoverlapping (d,4)) [p,6; t,2; word(pc+load1),load1_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
            read PC s = word(pc+head) /\ read A0 s = stop /\
            read A1 s = word_add p (word 4) /\ read A2 s = word_add d (word 2) /\
            read A3 s = word 4294963967 /\ read A4 s = t /\ read A5 s = word 0xf3010000 /\
            read(memory :> bytes16 p) s = x /\ read(memory :> bytes16(word_add p (word 4))) s = y /\
            read(memory :> bytes16 t) s = z /\ read events s = e)
       (\s. read PC s = word(if word_add d (word 6) = stop then pc+retpc else pc+head) /\
            read A1 s = word_add p (word 12) /\ read A2 s = word_add d (word 6) /\
            read A4 s = word_add t (word 2) /\
            read(memory :> bytes16 d) s = ntt_fqmul_c z x /\
            read(memory :> bytes16(word_add d (word 2))) s = ntt_fqmul_c (word_neg z) y /\
            read events s = APPEND
             [EventJump(word(pc+branch),word(if word_add d (word 6) = stop then pc+retpc else pc+head),
                        ~(word_add d (word 6) = stop));
              EventStore(word_add d (word 2),2);EventLoad(word_add p (word 4),2);
              EventStore(d,2);EventLoad(t,2);EventLoad(p,2)] e)
       (MAYCHANGE [PC;A1;A2;A4;A6;A7;T0] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes16 d; memory :> bytes16(word_add d (word 2))])`),
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;ntt_fqmul_c;RV32_MULCACHE_NEG_ZETA] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[RV32_MULCACHE_MONT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_MUL_AC]);;

let rv32_mulcache_coeff = new_definition
 `rv32_mulcache_coeff (x:num->int16) j (v:int16) <=>
     (ival v == mulcache (ival o x) j) (mod &3329) /\ abs(ival v) <= &3328`;;

let rv32_mulcache_event_rule name segment =
  let at = rv32_mulcache_at segment in
  let f = (at `\(d:int32) (p:int32) pc i. [EventJump(word(pc+branch),word(if i+1<64 then pc+head else pc+retpc),(i+1<64));
    EventStore(word_add d (word(4*i+2)),2);EventLoad(word_add p (word(8*i+6)),2);
    EventStore(word_add d (word(4*i)),2);
    EventLoad(word_add (word(pc+rodata_mlk_zetas)) (word(2*(64+i))),2);
    EventLoad(word_add p (word(8*i+2)),2)]`) in
  let vs,b = strip_abs f in
  let sym = try mk_const(name,[]) with Failure _ -> mk_var(name,type_of f) in
  new_definition(mk_eq(list_mk_comb(sym,vs),b));;

let RV32_MULCACHE_ADVANCE = prove
 (`!i (d:int32). i < 64 ==>
   (word_add d (word(4*i+6)) = word_add d (word 258) <=> ~(i+1<64))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RISCV_WORD_ADD_LCANCEL_EQ;GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 64 ==> 4*i+6 < 2 EXP 32`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let rv32_mulcache_with_events segment events =
  let f = fst(strip_comb(lhs(snd(strip_forall(concl events))))) in
  vsubst [f,mk_var("events_of",type_of f)] o rv32_mulcache_at segment;;

let RV32_MULCACHE_LOOP_RULE segment exec pair events =
  let at = rv32_mulcache_with_events segment events in
  prove
 ((at `!e d p x pc.
     aligned 2 d /\ aligned 2 p /\ aligned 4 (word pc:int32) /\
     ALL (nonoverlapping (d,256)) [p,512;word pc,libmlkem_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
            read PC s = word(pc+mlkem_poly_mulcache_compute) /\ C_ARGUMENTS [d;p] s /\
            (!k. k < 128 ==> read(memory :> bytes16(word_add (word(pc+rodata_mlk_zetas)) (word(2*k)))) s =
                              iword(EL k mlk_zetas)) /\
            (!k. k < 256 ==> read(memory :> bytes16(word_add p (word(2*k)))) s = x k) /\
            read events s = e)
       (\s. read PC s = word(pc+retpc) /\
            (!j. j < 128 ==> rv32_mulcache_coeff x j
                                 (read(memory :> bytes16(word_add d (word(2*j)))) s)) /\
            read events s = APPEND (ENUMERATEL 64 ((events_of:int32->int32->num->num->(32 address_uarch_event)list) d p pc)) e)
       (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(d,256)])`),
  let addr = [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
    ARITH_RULE `2*(4*i+1)=8*i+2 /\ 2*(4*i+3)=8*i+6 /\ 2*(2*i)=4*i /\
                2*(2*i+1)=4*i+2 /\ (8*i+2)+4=8*i+6 /\ (8*i+2)+12=8*(i+1)+6 /\
                2*(64+i)+2=2*(64+(i+1)) /\ 4*(i+1)+2=4*i+6`] in
  let table = `word_add (word(pc+rodata_mlk_zetas)) (word(2*(64+i))):int32` in
  let reads idx th = MP_TAC(SPEC idx th) THEN ANTS_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC addr THEN DISCH_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 2 (word(pc+rodata_mlk_zetas):int32)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  ENSURES_WHILE_UP2_TAC `64` (at `pc+head`) (at `pc+retpc`)
   (at `\i s. read A0 s = word_add d (word 258) /\ read A1 s = word_add p (word(8*i+6)) /\
          read A2 s = word_add d (word(4*i+2)) /\ read A3 s = word 4294963967 /\
          read A4 s = word_add (word(pc+rodata_mlk_zetas)) (word(2*(64+i))) /\
          read A5 s = word 0xf3010000 /\
          (!k. k < 128 ==> read(memory :> bytes16(word_add (word(pc+rodata_mlk_zetas)) (word(2*k)))) s =
                            iword(EL k mlk_zetas)) /\
          (!k. k < 256 ==> read(memory :> bytes16(word_add p (word(2*k)))) s = x k) /\
          (!j. j < 2*i ==> rv32_mulcache_coeff x j
                    (read(memory :> bytes16(word_add d (word(2*j)))) s)) /\
          read events s = APPEND (ENUMERATEL i ((events_of:int32->int32->num->num->(32 address_uarch_event)list) d p pc)) e`) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;LT;ENUMERATEL;APPEND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD;GSYM WORD_ADD_ASSOC] THEN CONV_TAC WORD_REDUCE_CONV;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> if free_in `x:num->int16` (concl th) && is_eq(snd(dest_imp(snd(dest_forall(concl th))))) then
      reads `4*i+1` th THEN reads `4*i+3` th else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if can (find_term ((=) `mlk_zetas`)) (concl th) then reads `64+i` th else NO_TAC) THEN
    MP_TAC(SPECL [`read events s0`;`word_add d (word(4*i)):int32`;`word_add p (word(8*i+2)):int32`;table;
       `(x:num->int16)(4*i+1)`;`(x:num->int16)(4*i+3)`;`iword(EL (64+i) mlk_zetas):int16`;
       `word_add d (word 258):int32`;`pc:num`] pair) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE (RV32_NTT_ALIGNED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC addr THEN RISCV_BIGSTEP_TAC exec "s1" THENL [CONV_TAC WORD_RULE;ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE addr) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC addr THEN ASM_SIMP_TAC[RV32_MULCACHE_ADVANCE] THEN
    REWRITE_TAC[ENUMERATEL_ADD1;GSYM APPEND_ASSOC;events;APPEND] THEN
    ASM_CASES_TAC `i+1<64` THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[ARITH_RULE `j<2*(i+1) <=> j<2*i \/ j=2*i \/ j=2*i+1`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC addr THEN
    ASM_REWRITE_TAC[rv32_mulcache_coeff] THEN
    MP_TAC(SPECL [`x:num->int16`;`i:num`] RV32_MULCACHE_COEFFICIENTS) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MESON_TAC[];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THEN ASM_REWRITE_TAC[]]);;

let RV32_MULCACHE_FULL_TAC segment loaded table exec loop events =
  let at = rv32_mulcache_with_events segment events in
  EXISTS_TAC (at `\d p pc ra. CONS (EventJump(word(pc+retpc),ra:int32,T))
                               (ENUMERATEL 64 ((events_of:int32->int32->num->num->(32 address_uarch_event)list) d p pc))`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES;
    MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP table) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RISCV_PAGE_ALIGNED_PC) THEN
  SUBGOAL_THEN `aligned 4 (word pc:int32)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC DIVIDES_CONV; ALL_TAC] THEN
  SUBGOAL_THEN (at `aligned_bytes_loaded s0 (word(pc+load1)) (segment:byte list)`) ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                       loaded) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`e:(32 address_uarch_event)list`;`d:int32`;`p:int32`;`x:num->int16`;`pc:num`]
               loop) THEN ASM_REWRITE_TAC[C_ARGUMENTS;ALL;NONOVERLAPPING_CLAUSES] THEN
  RISCV_BIGSTEP_TAC exec "s1" THEN RV32_IMAGE_STEPS_TAC exec [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[GSYM rv32_mulcache_coeff] THEN
  W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
  REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
   [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[events] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC];;
