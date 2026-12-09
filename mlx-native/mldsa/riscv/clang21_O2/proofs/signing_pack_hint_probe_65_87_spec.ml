(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_hints.ml";;

let mldsa_sign_hint_inrange_32 = new_definition
 `mldsa_sign_hint_inrange_32 (x:int32) <=> -- &261888 <= ival x /\ ival x <= &261888`;;

let MLDSA_SIGN_HINT32_OUT_OF_RANGE_STMT =
 `!x y. ~mldsa_sign_hint_inrange_32 x ==> mld_make_hint_32 x y`;;

let MLDSA_SIGN_HINT32_OUT_OF_RANGE = assume_spec MLDSA_SIGN_HINT32_OUT_OF_RANGE_STMT;;

let MLDSA_SIGN_HINT32_BOUNDARY_STMT =
 `!x y. mldsa_sign_hint_inrange_32 x ==> (mld_make_hint_32 x y <=> ~(y=word 0) /\ x=word 4294705408)`;;

let MLDSA_SIGN_HINT32_BOUNDARY = assume_spec MLDSA_SIGN_HINT32_BOUNDARY_STMT;;

let MLDSA_SIGN_HINT32_OUT_STMT =
 `!x:int32. 523776 < val(word_add x (word 261888)) <=> ~mldsa_sign_hint_inrange_32 x`;;

let MLDSA_SIGN_HINT32_OUT = assume_spec MLDSA_SIGN_HINT32_OUT_STMT;;

(* Both entries use the same interval test and only read the high
   coefficient on its in-range edge. *)
let mldsa_signing_wide_hint_probe name head inc count =
  let n=mk_small_numeral in
  let exec=MLDSA_SIGNING_EXEC name (head,head+36) in
  let at=vsubst[n head,`head:num`;n inc,`inc:num`;n count,`count:num`] in
  let decisions=W(fun (asl,_) -> let facts=map snd (filter (fun (_,th)->
    let t=concl th in let t=if is_neg t then rand t else t in
    mem (fst(strip_comb t)) [`mldsa_sign_hint_inrange_32`;`mld_make_hint_32`]) asl) in
    RULE_ASSUM_TAC(fun th->if is_eq(concl th) then REWRITE_RULE facts th else th)) in
  let trace=at(vsubst[n(head+8),`first:num`;n(head+12),`loadhi:num`;n(head+32),`last:num`;
    n(head+36),`fall:num`]
   `if mldsa_sign_hint_inrange_32 x then
      let hit=mld_make_hint_32 x y in
      [EventJump(word(pc+last),word(if hit then pc+fall else pc+inc),~hit);EventLoad(b,4);
         EventJump(word(pc+first),word(pc+loadhi),F);EventLoad(a,4)]
    else [EventJump(word(pc+first),word(pc+count),T);EventLoad(a,4)] :(32 address_uarch_event)list`) in
  prove(at `!pc a b x y. aligned 4 a /\ aligned 4 b ==>
    ?delta. !e. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+head) /\ read A1 s=a /\ read A2 s=b /\ read S9 s=word 261888 /\
           read S10 s=(word 4294705408:int32) /\ read S11 s=(word 523776:int32) /\
           read(memory :> bytes32 a) s=x /\ read(memory :> bytes32 b) s=y /\ read events s=e)
      (\s. read PC s=word(if mld_make_hint_32 x y then pc+count else pc+inc) /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [a,4;b,4] [])
      (MAYCHANGE [PC;A3;A4] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `mldsa_sign_hint_inrange_32 x` THENL
    [ASM_CASES_TAC `mld_make_hint_32 x y`;ALL_TAC] THEN
    TRY(FIRST_ASSUM(fun th->if concl th=`~mldsa_sign_hint_inrange_32 x` then
      ASSUME_TAC(MATCH_MP (SPECL[`x:int32`;`y:int32`] MLDSA_SIGN_HINT32_OUT_OF_RANGE) th) else NO_TAC)) THEN
    EXISTS_TAC trace THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SIGN_HINT32_OUT]) THEN decisions THEN
    (W(fun (asl,_) -> if exists (fun (_,th)->concl th=`mldsa_sign_hint_inrange_32 x`) asl then
      RV32_IMAGE_STEPS_TAC exec (4--9) THEN
      let gate=prove
       (`!(x:int32) (y:int32). ~(word_or (if word_ult (word 0) (word_xor x (word 4294705408)) then word 1 else word 0)
                               (if word_ult y (word 1) then word 1 else word 0):int32=word 0) <=>
                    ~(~(y=word 0) /\ x=word 4294705408)`,
        BITBLAST_TAC) in
      RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[word_ult;relational2;VAL_WORD_0;VAL_WORD_1] gate]) THEN
      FIRST_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[SYM(MATCH_MP (SPECL[`x:int32`;`y:int32`] MLDSA_SIGN_HINT32_BOUNDARY) th)])) THEN
      decisions
     else ALL_TAC)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_HINT_PROBE  = assuming_proofs (fun () ->
  mldsa_signing_wide_hint_probe "sign_hint_probe_65" 0xc350 0xc340 0xc374);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_HINT_PROBE  = assuming_proofs (fun () ->
  mldsa_signing_wide_hint_probe "sign_hint_probe_87" 0x10788 0x10778 0x107ac);;
