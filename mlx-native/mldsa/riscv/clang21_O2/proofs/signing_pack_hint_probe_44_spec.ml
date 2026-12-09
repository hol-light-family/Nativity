(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_hints.ml";;

let mldsa_sign_hint_inrange = new_definition
 `mldsa_sign_hint_inrange (x:int32) <=> -- &95232 <= ival x /\ ival x <= &95232`;;

let MLDSA_SIGN_HINT_OUT_OF_RANGE_STMT =
 `!x y. ~mldsa_sign_hint_inrange x ==> mld_make_hint_88 x y`;;

let MLDSA_SIGN_HINT_OUT_OF_RANGE = assume_spec MLDSA_SIGN_HINT_OUT_OF_RANGE_STMT;;

let MLDSA_SIGN_HINT_BOUNDARY_STMT =
 `!x y. mldsa_sign_hint_inrange x ==> (mld_make_hint_88 x y <=> ~(y=word 0) /\ x=word 4294872064)`;;

let MLDSA_SIGN_HINT_BOUNDARY = assume_spec MLDSA_SIGN_HINT_BOUNDARY_STMT;;

let MLDSA_SIGN_HINT_OUT_STMT =
 `!x:int32. 190464 < val(word_add x (word 95232)) <=> ~mldsa_sign_hint_inrange x`;;

let MLDSA_SIGN_HINT_OUT = assume_spec MLDSA_SIGN_HINT_OUT_STMT;;

(* Each row first checks the signed interval with an unsigned branch.
   Inside the interval it reads the unpacked high word and checks the
   equality cases. Row one has an extra jump to its count test. *)
let mldsa_sign44_hint_probe row =
  let head,inc,count=el row [0x6a9c,0x6a8c,0x6ac0;0x6b30,0x6b20,0x6b10;
                              0x6ba4,0x6b94,0x6bc8;0x6c24,0x6c14,0x6c48] in
  let odd=row mod 2=1 in
  let lo,hi,neg,twice=if odd then `A1`,(if row=3 then `S0` else `A6`),`A3`,`A4`
                       else `A5`,`A6`,`A2`,`A3` in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_probe_"^string_of_int row) (head,head+(if row=1 then 40 else 36)) in
  let n=mk_small_numeral in
  let at=vsubst[n head,`head:num`;n inc,`inc:num`;n count,`count:num`;lo,`lo:(riscvstate,int32)component`;
    hi,`hi:(riscvstate,int32)component`;neg,`neg:(riscvstate,int32)component`;twice,`twice:(riscvstate,int32)component`;
    (if row=3 then `A6` else `T0`),`scratch:(riscvstate,int32)component`] in
  let decisions=W(fun (asl,_) -> let facts=map snd (filter (fun (_,th)->
    let t=concl th in let t=if is_neg t then rand t else t in
    mem (fst(strip_comb t)) [`mldsa_sign_hint_inrange`;`mld_make_hint_88`]) asl) in
    RULE_ASSUM_TAC(fun th->if is_eq(concl th) then REWRITE_RULE facts th else th)) in
  let trace=at(vsubst[n(head+8),`first:num`;n(head+12),`loadhi:num`;n(head+32),`last:num`;
    n(head+36),`fall:num`;(if row=1 then `T` else `F`),`extra:bool`]
   `if mldsa_sign_hint_inrange x then
      let hit=mld_make_hint_88 x y in
      APPEND (if extra /\ hit then [EventJump(word(pc+fall),word(pc+count),T)] else [])
        [EventJump(word(pc+last),word(if hit then pc+fall else pc+inc),~hit);EventLoad(b,4);
         EventJump(word(pc+first),word(pc+loadhi),F);EventLoad(a,4)]
    else [EventJump(word(pc+first),word(pc+count),T);EventLoad(a,4)] :(32 address_uarch_event)list`) in
  prove(at `!pc a b x y. aligned 4 a /\ aligned 4 b ==>
    ?delta. !e. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+head) /\ read lo s=a /\ read hi s=b /\ read S5 s=word 95232 /\
           read neg s=(word 4294872064:int32) /\ read twice s=(word 190464:int32) /\
           read(memory :> bytes32 a) s=x /\ read(memory :> bytes32 b) s=y /\ read events s=e)
      (\s. read PC s=word(if mld_make_hint_88 x y then pc+count else pc+inc) /\ read events s=APPEND delta e /\
           memaccess_inbounds delta [a,4;b,4] [])
      (MAYCHANGE [PC;A7;scratch] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `mldsa_sign_hint_inrange x` THENL
    [ASM_CASES_TAC `mld_make_hint_88 x y`;ALL_TAC] THEN
    TRY(FIRST_ASSUM(fun th->if concl th=`~mldsa_sign_hint_inrange x` then
      ASSUME_TAC(MATCH_MP (SPECL[`x:int32`;`y:int32`] MLDSA_SIGN_HINT_OUT_OF_RANGE) th) else NO_TAC)) THEN
    EXISTS_TAC trace THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;APPEND] THEN GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SIGN_HINT_OUT]) THEN decisions THEN
    (W(fun (asl,_) -> if exists (fun (_,th)->concl th=`mldsa_sign_hint_inrange x`) asl then
      RV32_IMAGE_STEPS_TAC exec (4--9) THEN
      let gate=prove
       (`!(x:int32) (y:int32). ~(word_or (if word_ult (word 0) (word_xor x (word 4294872064)) then word 1 else word 0)
                               (if word_ult y (word 1) then word 1 else word 0):int32=word 0) <=>
                    ~(~(y=word 0) /\ x=word 4294872064)`,
        BITBLAST_TAC) in
      RULE_ASSUM_TAC(REWRITE_RULE[REWRITE_RULE[word_ult;relational2;VAL_WORD_0;VAL_WORD_1] gate]) THEN
      FIRST_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[SYM(MATCH_MP (SPECL[`x:int32`;`y:int32`] MLDSA_SIGN_HINT_BOUNDARY) th)])) THEN
      decisions THEN
      (if row=1 && exists(fun (_,th)->concl th=`mld_make_hint_88 x y`) asl then RV32_IMAGE_STEPS_TAC exec [10] else ALL_TAC)
     else ALL_TAC)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_PACK_SIG_H_44_CLANG21_O2_HINT_PROBE  = assuming_proofs (fun () ->
  map mldsa_sign44_hint_probe (0--3));;
