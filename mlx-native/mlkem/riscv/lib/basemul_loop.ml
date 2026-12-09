(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/basemul_spec.ml";;
needs "mlkem/riscv/lib/ntt_loop.ml";;
needs "lib/riscv/event_bounds.ml";;

let rv32_basemul_shift p stride i =
  vsubst[p,`p:int32`;mk_small_numeral stride,`n:num`;i,`i:num`] `word_add p (word(n*i)):int32`;;

let rv32_basemul_loop_data k =
  let at = vsubst[mk_small_numeral(256*k),`n:num`;mk_small_numeral(128*k),`h:num`;
                  mk_small_numeral k,`k:num`] in
  let reads = at
    `(!u. u<n ==> read(memory :> bytes16(word_add a (word(2*u)))) s = x u) /\
     (!u. u<n ==> read(memory :> bytes16(word_add b (word(2*u)))) s = y u) /\
     (!u. u<h ==> read(memory :> bytes16(word_add c (word(2*u)))) s = z u)` in
  let outputs = at `!j. j < i ==> rv32_basemul_ok k x y z j
          (read(memory :> bytes16(word_add d (word(4*j)))) s)
          (read(memory :> bytes16(word_add d (word(4*j+2)))) s)` in
  reads,outputs;;

let RV32_BASEMUL_NORMALIZE_CONV =
  let address = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
    WORD_RULE `word_sub (word_add p off) off:int32 = p`;WORD_ADD_0] in
  let numeral tm =
    let h,args = strip_comb tm in
    if length args=1 && type_of(hd args) = `:num` &&
       (free_in `i:num` (hd args) || free_in `j:num` (hd args)) &&
       (h = `word:num->int32` || mem h [`x:num->int16`;`y:num->int16`;`z:num->int16`]) then
      RAND_CONV NUM_NORMALIZE_CONV tm else failwith "RV32_BASEMUL_NORMALIZE_CONV" in
  address THENC NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV numeral;;
