(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "lib/layout.ml";;

(* The scaled pair product used by the three cached base multiplications.
   x and y give the two coefficients of each vector entry, and c gives its
   precomputed odd coefficient. The integer sum is before the Montgomery
   reduction. The FIPS row lemmas use the same inverse factor of 169. *)

let rv32_basemul_sum = new_definition
 `rv32_basemul_sum k odd (x:num->int16) (y:num->int16) (c:num->int16) =
    &169 * isum {j | j < k} (\j.
      if odd then ival(x(2*j+1)) * ival(y(2*j)) + ival(x(2*j)) * ival(y(2*j+1))
      else ival(x(2*j+1)) * ival(c j) + ival(x(2*j)) * ival(y(2*j)))`;;

let rv32_basemul_slice = new_definition
 `rv32_basemul_slice (v:num->int16) i u = v(256*(u DIV 2)+2*i+u MOD 2)`;;

let rv32_basemul_ok = new_definition
 `rv32_basemul_ok k x y z i v w <=>
    ((!u. u<256*k ==> abs(ival(x u:int16)) <= &4096) ==>
     (ival(v:int16) == rv32_basemul_sum k F (rv32_basemul_slice x i)
                         (rv32_basemul_slice y i) (\j. z(128*j+i))) (mod &3329) /\
     (ival(w:int16) == rv32_basemul_sum k T (rv32_basemul_slice x i)
                         (rv32_basemul_slice y i) (\j. z(128*j+i))) (mod &3329))`;;


let rv32_basemul_image_stmt image frame k trace functional =
  let at = vsubst[mk_small_numeral frame,`frame:num`;mk_small_numeral(512*k),`vsize:num`;
    mk_small_numeral(256*k),`vcount:num`;mk_small_numeral(128*k),`ccount:num`;mk_small_numeral k,`k:num`;
    mk_small_numeral(layout("mlkem" ^ string_of_int(256*k) ^ "_polyvec_basemul_acc_montgomery_cached")),`entry:num`] in
  let pre = [vsubst [image,`image:num->num->num->num->(int32#byte list)list`]
    `ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc mc mf mr)`;
    `read PC s = word(pc+entry)`;`read SP s = sp`;`read RA s = ra`;`C_ARGUMENTS [d;a;b;c] s`] @
    (if functional then [`!i. i<vcount ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i`;
       `!i. i<vcount ==> read(memory :> bytes16(word_add b (word(2*i)))) s = y i`;
       `!i. i<ccount ==> read(memory :> bytes16(word_add c (word(2*i)))) s = z i`] else []) @
    (if trace then [`read events s = e`] else []) in
  let post = [`read PC s = ra`] @ (if functional then [`!j. j<128 ==> rv32_basemul_ok k x y z j
    (read(memory :> bytes16(word_add d (word(4*j)))) s)
    (read(memory :> bytes16(word_add d (word(4*j+2)))) s)`] else []) @ (if trace then
    [`?es. read events s = APPEND es e /\ es = f (d:int32) a b c (pc:num) (word_sub sp (word frame)) (ra:int32) /\
          memaccess_inbounds es [a,vsize;b,vsize;c,vcount;word_sub sp (word frame),frame]
                               [d,512;word_sub sp (word frame),frame]`] else []) in
  let state l = mk_abs(`s:riscvstate`,list_mk_conj l) in
  let body = at(vsubst[state pre,`P:riscvstate->bool`;state post,`Q:riscvstate->bool`]
   `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 (ra:int32) /\ aligned 2 a /\ aligned 2 b /\ aligned 2 c /\ aligned 2 d /\
    nonoverlapping (d,512) (word_sub sp (word frame),frame) /\
    ALLPAIRS nonoverlapping [d,512;word_sub sp (word frame),frame]
                            [a,vsize;b,vsize;c,vcount;word pc,libmlkem_size] ==>
    ensures riscv P Q (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                       MAYCHANGE [memory :> bytes(d,512);memory :> bytes(word_sub sp (word frame),frame)])`) in
  let args = (if trace then [`e:(32 address_uarch_event)list`] else []) @
   [`d:int32`;`a:int32`;`b:int32`;`c:int32`] @
   (if functional then [`x:num->int16`;`y:num->int16`;`z:num->int16`] else []) @
   [`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`ra:int32`] in
  let stmt = list_mk_forall(args,body) in
  if trace then mk_exists(`f:int32->int32->int32->int32->num->int32->int32->(32 address_uarch_event)list`,stmt)
  else stmt;;
