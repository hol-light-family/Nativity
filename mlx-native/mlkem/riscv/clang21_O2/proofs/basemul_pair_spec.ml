(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/lib/montgomery.ml";;
needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;

needs "mlkem/riscv/lib/basemul_arith.ml";;

let rv32_basemul_loop k = match k with
  | 2 -> 0xa4a8,0xa548,16
  | 3 -> 0xd464,0xd53c,32
  | 4 -> 0x4ec8,0x4fd0,48
  | _ -> failwith "rv32_basemul_loop";;

let rv32_basemul_exec k =
  MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_polyvec_basemul_acc_montgomery_cached");;

let rv32_basemul_at p off =
  if off=0 then p else vsubst[p,`p:int32`;mk_small_numeral off,`off:num`] `word_add p (word off):int32`;;

let rv32_basemul_reads k =
  let data j =
    let xy f base h = rv32_basemul_at base (512*j+2*h), mk_comb(f,mk_small_numeral(2*j+h)) in
    [xy `x:num->int16` `a:int32` 0;xy `x:num->int16` `a:int32` 1;
     rv32_basemul_at `c:int32` (256*j),mk_comb(`z:num->int16`,mk_small_numeral j);
     xy `y:num->int16` `b:int32` 0;xy `y:num->int16` `b:int32` 1] in
  let lanes = map data (0--(k-1)) in
  if k=3 then map (el 2) lanes @ flat(map (fun l->[el 0 l;el 1 l;el 3 l;el 4 l]) lanes)
  else flat lanes;;

let rv32_basemul_registers k tail =
  let inc = if tail then 4 else 0 and bias = if k=2 then 512 else 1024 in
  let ptr r p off = r,rv32_basemul_at p off in
  if k=3 then
    (if tail then [`A4`,`word_add off (word 4):int32`;ptr `A3` `c:int32` 514]
     else [`A0`,`word_sub d off:int32`;`A1`,`word_sub a off:int32`;`A2`,`word_sub b off:int32`;
           ptr `A3` `c:int32` 512;`A4`,`off:int32`;`A5`,`word 0xf3010000:int32`;
           `A6`,`word 4294963967:int32`;`A7`,`word 512:int32`])
  else [ptr `A0` `d:int32` (2+inc);ptr `A2` `b:int32` (bias+inc);
        ptr `A3` `c:int32` (bias/2+inc/2);ptr `A4` `a:int32` (bias+inc)] @
       (if tail then [] else [`A1`,`stop:int32`;`A5`,`word 4294963967:int32`;`A6`,`word 0xf3010000:int32`]);;

let rv32_basemul_again k =
  if k=3 then `~(word_add off (word 4):int32 = word 512)` else
  mk_neg(mk_eq(assoc `A4` (rv32_basemul_registers k true),`stop:int32`));;

let rv32_basemul_pair_events k =
  let first,branch,_ = rv32_basemul_loop k in
  let jump = vsubst [mk_small_numeral first,`first:num`;mk_small_numeral branch,`branch:num`;
     mk_small_numeral(branch+4),`exitpc:num`;rv32_basemul_again k,`again:bool`]
   `EventJump(word(pc+branch):int32,word(if again then pc+first else pc+exitpc),again)` in
  let loads = map (fun (p,_) -> vsubst[p,`p:int32`] `EventLoad(p:int32,2)`) (rev(rv32_basemul_reads k)) in
  mk_list(jump::`EventStore(word_add d (word 2):int32,2)`::`EventStore(d:int32,2)`::loads,
          `:32 address_uarch_event`);;

let rv32_basemul_pair_stmt k =
  let first,branch,_ = rv32_basemul_loop k in
  let reg (r,v) = mk_eq(list_mk_icomb "read" [r;`s:riscvstate`],v) in
  let read (p,v) = vsubst[p,`p:int32`;v,`v:int16`] `read(memory :> bytes16 p) s = v` in
  let state cs = mk_abs(`s:riscvstate`,list_mk_conj cs) in
  let entry = state([`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;
    vsubst[mk_small_numeral first,`first:num`] `read PC s = word(pc+first)`] @
    map reg (rv32_basemul_registers k false) @ map read (rv32_basemul_reads k) @ [`read events s = e`]) in
  let at = vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(2*k),`count:num`;
     mk_small_numeral first,`first:num`;mk_small_numeral(branch+4),`exitpc:num`;
     rv32_basemul_again k,`again:bool`;rv32_basemul_pair_events k,`es:(32 address_uarch_event)list`] in
  let post = state([at `read PC s = word(if again then pc+first else pc+exitpc)`] @
    map reg (rv32_basemul_registers k true) @
    [at `(!j. j<count ==> abs(ival(x j:int16)) <= &4096) ==>
          (ival(read(memory :> bytes16 d) s) == rv32_basemul_sum k F x y z) (mod &3329) /\
          (ival(read(memory :> bytes16(word_add d (word 2))) s) == rv32_basemul_sum k T x y z) (mod &3329)`;
     at `read events s = APPEND es e`]) in
  let saved = if k=2 then 2 else if k=3 then 7 else 10 in
  let regs = mk_list((if k=3 then [`A3`;`A4`] else [`A0`;`A2`;`A3`;`A4`;`A7`]) @
    [`PC`;`T0`;`T1`;`T2`;`T3`;`T4`;`T5`;`T6`] @
    map (fun j -> parse_term("S" ^ string_of_int j)) (0--(saved-1)),type_of `PC`) in
  let stmt = vsubst[entry,`P:riscvstate->bool`;post,`Q:riscvstate->bool`;regs,`regs:((riscvstate,int32)component)list`]
    `aligned 2 (a:int32) /\ aligned 2 (b:int32) /\ aligned 2 (c:int32) /\ aligned 2 d /\
     nonoverlapping (d,4) (word(pc+load1),load1_size)
     ==> ensures riscv P Q (MAYCHANGE (regs:((riscvstate,int32)component)list) ,, MAYCHANGE [events] ,,
                        MAYCHANGE [memory :> bytes16 d;memory :> bytes16(word_add d (word 2))])` in
  let args = [`e:(32 address_uarch_event)list`;`a:int32`;`b:int32`;`c:int32`;`d:int32`;
              `x:num->int16`;`y:num->int16`;`z:num->int16`;`pc:num`] @
              [if k=3 then `off:int32` else `stop:int32`] in
  list_mk_forall(args,stmt);;

let RV32_BASEMUL_PAIR_RULE k exec =
  let first,branch,_ = rv32_basemul_loop k in
  let limit = mk_small_numeral(2*k) in
  let addback = WORD_RULE `word_add (word_sub p off) off:int32 = p` in
  prove(rv32_basemul_pair_stmt k,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun n -> RV32_IMAGE_STEPS_TAC exec [n] THEN
      (if k=3 && mem n [1;3;34] then RULE_ASSUM_TAC(REWRITE_RULE[addback]) else ALL_TAC))
      (1--((branch-first)/4+1)) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[APPEND;RV32_BASEMUL_MONT;addback] THEN
    ASM_CASES_TAC (rv32_basemul_again k) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> let _ = dest_forall(concl th) in
      MAP_EVERY (fun n -> let z = mk_small_numeral n in
        ASSUME_TAC(MATCH_MP (SPEC z th) (EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool` z limit)))))
        (0--(2*k-1))) THEN CONJ_TAC THEN RV32_BASEMUL_CONG_TAC k);;

let RV32_BASEMUL_K2_EXEC = rv32_basemul_exec 2;;
let RV32_BASEMUL_K3_EXEC = rv32_basemul_exec 3;;
let RV32_BASEMUL_K4_EXEC = rv32_basemul_exec 4;;

let RV32_BASEMUL_K2_PAIR = assuming_proofs (fun () -> RV32_BASEMUL_PAIR_RULE 2 RV32_BASEMUL_K2_EXEC);;
let RV32_BASEMUL_K3_PAIR = assuming_proofs (fun () -> RV32_BASEMUL_PAIR_RULE 3 RV32_BASEMUL_K3_EXEC);;
let RV32_BASEMUL_K4_PAIR = assuming_proofs (fun () -> RV32_BASEMUL_PAIR_RULE 4 RV32_BASEMUL_K4_EXEC);;
