(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_spec.ml";;

(* Both nibble tests run even if the low nibble fills the polynomial.
   The high store also tests the updated count. These three outcomes
   determine all branches and output addresses for one input byte. *)
let mldsa_rv32_eta_byte_events = new_definition
 `mldsa_rv32_eta_byte_events pc first high guard finish (p:int32) (a:int32) n lo hi =
    let ip = \i. word(pc+i):int32 in
    let dst = \k. word_add a (word(4*k)) in
    let k = if lo then n+1 else n in
    let low = if lo then [EventStore(dst n,4);EventJump(ip(first+8),ip(first+12),F)]
              else [EventJump(ip(first+8),ip high,T)] in
    let top = if hi then
                if k<256 then [EventStore(dst k,4);EventJump(ip(guard+4),ip(guard+8),F);EventJump(ip guard,ip(guard+4),F)]
                else [EventJump(ip(guard+4),ip finish,T);EventJump(ip guard,ip(guard+4),F)]
              else [EventJump(ip guard,ip finish,T)] in
    APPEND top (APPEND low [EventLoad(p,1)])`;;

let mldsa_rv32_eta_byte_rule eta first disp raw ctr out temps constants =
  let num = mk_small_numeral and short = eta=4 in
  let half = if short then 8 else 13 in
  let high = first+4*half and finish=first+8*half in
  let guard=high+(if short then 0 else 4) in
  let reg r=mk_mconst(r,`:(riscvstate,int32)component`) in
  let s=`s:riscvstate` in
  let fixed=list_mk_conj(map(fun(r,v)->mk_eq(list_mk_icomb "read" [reg r;s],mk_icomb(`word:num->int32`,num v)))constants) in
  let vars,goal=strip_forall
   `!pc e p a n (b:num->byte) j.
     aligned 4 (word pc:int32) /\ aligned 4 a /\ n<256 /\ nonoverlapping (a,1024) (word pc,libmldsa_size) ==>
     ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+first) /\ read raw s=word_sub p (word disp) /\ FIXED s /\
           read ctr s=(word n:int32) /\ read out s=a /\ read(memory :> bytes8 p) s=b j /\ read events s=e)
      (\s. let low=mld_rej_eta_nibble b (2*j) in let top=mld_rej_eta_nibble b (2*j+1) in
           let lo=mld_rej_eta_valid eta low in let hi=mld_rej_eta_valid eta top in
           let k=if lo then n+1 else n in
           read PC s=word(pc+finish) /\ read ctr s=word(if hi /\ k<256 then k+1 else k) /\
           (lo ==> read(memory :> bytes32(word_add a (word(4*n)))) s=mld_rej_eta_coeff eta low) /\
           (hi /\ k<256 ==> read(memory :> bytes32(word_add a (word(4*k)))) s=mld_rej_eta_coeff eta top) /\
           read events s=APPEND (mldsa_rv32_eta_byte_events pc first high guard finish p a n lo hi) e)
      (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add a (word(4*n)),4*(256-n))])` in
  let bind=vsubst[reg raw,`raw:(riscvstate,int32)component`;reg ctr,`ctr:(riscvstate,int32)component`;
    reg out,`out:(riscvstate,int32)component`;mk_abs(s,fixed),`FIXED:riscvstate->bool`;
    num first,`first:num`;num disp,`disp:num`;num high,`high:num`;num guard,`guard:num`;num finish,`finish:num`;num eta,`eta:num`;
    mk_list(map reg ("PC"::raw::ctr::temps),`:(riscvstate,int32)component`),`regs:((riscvstate,int32)component)list`] in
  let stmt=list_mk_forall(vars,bind goal) in
  let exec=MLDSA_SIGNING_EXEC ("eta_byte_"^string_of_int first) (first,finish) in
  let reject_lo=if short then `8<val(word_and (word_zx((b:num->byte) j)) (word 15):int32)`
    else `word_and (word_zx((b:num->byte) j)) (word 15):int32=word 15` in
  let reject_hi=if short then `143<val((b:num->byte) j)` else `word_ushr (word_zx((b:num->byte) j)) 4:int32=word 15` in
  let cases=if short then [MLDSA_ETA_HIGH_VALID4;MLDSA_ETA4_VALID] else [MLDSA_ETA_LOW_VALID2;MLDSA_ETA_HIGH_VALID2] in
  let norm=[WORD_SHL_WORD;ARITH_RULE `2 EXP 2=4`;GSYM WORD_ADD] in
  let addr=WORD_RULE(bind `word_add (word_sub p (word disp)) (word disp):int32=p`) in
  let stores first last = RV32_IMAGE_STEPS_TAC exec (first--(last-1)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE norm) THEN RV32_IMAGE_STEPS_TAC exec [last] in
  let topstep=half+(if short then 1 else 2) in
  let upper k =
    (if short then ALL_TAC else RV32_IMAGE_STEPS_TAC exec [half+1]) THEN
    ASM_CASES_TAC reject_hi THEN RV32_IMAGE_STEPS_TAC exec [topstep] THENL [ALL_TAC;
      ASM_CASES_TAC (vsubst[k,`k:num`] `255<k`) THEN RV32_IMAGE_STEPS_TAC exec [topstep+1] THENL
       [ALL_TAC;stores (topstep+2) (2*half)]] in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open eta-byte theorem" in
  prove(stmt,REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;WORD_SUB_0] THEN
    SUBGOAL_THEN `aligned 4 (word_add a (word(4*n)):int32) /\ aligned 4 (word_add a (word(4*(n+1))):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
    SUBGOAL_THEN `val(word n:int32)=n /\ val(word(n+1):int32)=n+1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `nonoverlapping (word_add a (word(4*n)):int32,4) (word_add a (word(4*(n+1))),4)` ASSUME_TAC THENL
     [NONOVERLAPPING_TAC;ALL_TAC] THEN
    (if short then SUBGOAL_THEN `val(word_zx((b:num->byte) j):int32)=val(b j)` ASSUME_TAC THENL
      [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_8;DIMINDEX_32;ARITH];ALL_TAC] else ALL_TAC) THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN (bind `read(memory :> bytes8(word_add (word_sub p (word disp)) (word disp))) s0=(b:num->byte) j`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[addr];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec [1;2] THEN ASM_CASES_TAC reject_lo THEN RV32_IMAGE_STEPS_TAC exec [3] THENL
     [upper `n:num`;stores 4 half THEN RULE_ASSUM_TAC(REWRITE_RULE norm) THEN upper `n+1`] THEN
    ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[MLDSA_ETA_LOW;MLDSA_ETA_HIGH] THEN
    REWRITE_TAC[MLDSA_ETA_HIGH_VALID4] THEN REWRITE_TAC cases THEN
    ASM_REWRITE_TAC(cases@[MLDSA_ETA_LOW;MLDSA_ETA_HIGH;mldsa_rv32_eta_byte_events;LET_DEF;LET_END_DEF;
      addr;WORD_SUB_0;APPEND;GSYM APPEND_ASSOC;GSYM WORD_ADD;ARITH_RULE `k<256 <=> ~(255<k)`;
      REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_ETA_LOW_COEFF2;REWRITE_RULE[LET_DEF;LET_END_DEF] MLDSA_ETA_HIGH_COEFF2;MLDSA_ETA4_COEFF]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND] THEN TRY ASM_ARITH_TAC);;

let mldsa_rv32_eta2_initial offset =
  let run (first,disp,raw,ctr,out) =
    let temps,cs = if disp=0 then ["A6";"A7";"T0"],["A0",15;"A1",255;"A2",205]
                   else ["A7";"T0";"T1"],["A1",15;"A2",255;"A3",205] in
    mldsa_rv32_eta_byte_rule 2 (offset+first) disp raw ctr out temps cs in
  map run [0x80c4,0,"A5","S8","S4";0x8164,160,"A6","S9","S3";
           0x8200,320,"A6","S10","S2";0x829c,480,"A6","S11","T2"];;

let mldsa_rv32_eta2_refill offset =
  map (fun(first,ctr,out)->mldsa_rv32_eta_byte_rule 2 (offset+first) 0 "A1" ctr out
    ["A2";"A3";"A4"] ["S6",15;"S7",255;"S5",205])
    [0x83c4,"S8","T5";0x8470,"S9","T3";0x84f8,"S10","S2";0x8584,"S11","A5"];;

let MLDSA44_ETA_INITIAL_BYTES  = assuming_proofs (fun () ->
  mldsa_rv32_eta2_initial 0);;

let MLDSA44_ETA_REFILL_BYTES  = assuming_proofs (fun () ->
  mldsa_rv32_eta2_refill 0);;

let MLDSA65_ETA_INITIAL_BYTES  = assuming_proofs (fun () ->
  map (fun(first,disp,raw,ctr,out)->
    let temps,cs = if disp=0 then ["A7";"T0"],["A0",8;"A1",4;"A2",143;"A3",255]
                   else ["T0";"T1"],["A1",8;"A2",4;"A3",143;"A4",255] in
    mldsa_rv32_eta_byte_rule 4 first disp raw ctr out temps cs)
    [0xc798,0,"A6","S8","S3";0xc818,288,"A7","S9","S2";0xc890,576,"A7","S10","T3";
     0xc908,864,"A7","S11","T2"]);;

let MLDSA65_ETA_REFILL_BYTES  = assuming_proofs (fun () ->
  map (fun(first,ctr,out,temp)->mldsa_rv32_eta_byte_rule 4 first 0 "A1" ctr out
    ["A2";temp] ["S6",8;"S7",4;"S5",143;"S1",255])
    [0xca04,"S8","T5","T0";0xca88,"S9","T3","T0";0xcae8,"S10","A5","T0";0xcb4c,"S11","A4","A5"]);;

let MLDSA87_ETA_INITIAL_BYTES  = assuming_proofs (fun () ->
  mldsa_rv32_eta2_initial 0x8b0c);;

let MLDSA87_ETA_REFILL_BYTES  = assuming_proofs (fun () ->
  mldsa_rv32_eta2_refill 0x8b0c);;
