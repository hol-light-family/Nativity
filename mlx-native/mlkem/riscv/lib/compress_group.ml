(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/compress_field.ml";;
needs "lib/mlkem_native_image.ml";;

let rv32_compress_group_rule name bits encode =
  let at = rv32_compress_field_terms bits and _,lanes,_,_ = rv32_compress_format bits in
  let lane j = if j=0 then at `(x:num->int16)(lanes*i)` else
    at(vsubst [mk_small_numeral j,`j:num`] `(x:num->int16)(lanes*i+j)`) in
  let rec join n =
    let field = encode (lane(n-1)) in
    if n=1 then field else
    let low = join (n-1) and ty = mk_word_ty(Num.num_of_int(bits*n)) in
    list_mk_comb(mk_const("word_join",
      type_match (get_const_type "word_join") (mk_fun_ty (type_of field) (mk_fun_ty (type_of low) ty)) []),[field;low]) in
  let body = list_mk_abs([`x:num->int16`;`i:num`],join lanes) in
  let f = try mk_const(name,[]) with Failure _ -> mk_var(name,type_of body) in
  new_definition(mk_eq(f,body));;

let rv32_compress_group bits =
  rv32_compress_group_rule ("rv32_compress_d" ^ string_of_int bits ^ "_group") bits
    (fun x -> rv32_compress_slice bits (rv32_compress_raw bits x));;

let rv32_compress_prefix = define
 `rv32_compress_prefix stride (g:num->num) 0 = 0 /\
  rv32_compress_prefix stride g (SUC i) =
    rv32_compress_prefix stride g i + 2 EXP (8*stride*i)*g i`;;

let RV32_COMPRESS_PREFIX_RULE bits group field =
  let at = rv32_compress_field_terms bits and _,lanes,_,_ = rv32_compress_format bits in
  let j = `j:num` and x = `x:num->int16` in
  let value = mk_abs(j,mk_icomb(`val:N word->num`,list_mk_comb(lhs(concl group),[x;j]))) in
  let rec simple n =
    if n<2 then [] else
    let dim i = mk_finty(Num.num_of_int i) in
    let th = INST_TYPE [dim bits,`:M`;dim((n-1)*bits),`:N`;dim(n*bits),`:P`] VAL_WORD_JOIN_SIMPLE in
    CONV_RULE(DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV) th :: simple(n-1) in
  let sum = `nsum {j | j < lanes*i} (\j. ((scale*val((x:num->int16) j)+3329) DIV 6658) MOD fields * 2 EXP (bits*j))` in
  let body = at(mk_imp(`i<=groups`, mk_eq(list_mk_icomb "rv32_compress_prefix" [`stride:num`;value;`i:num`],sum))) in
  let stmt = mk_forall(x,mk_imp(`!j. j<256 ==> val((x:num->int16) j)<3329`,mk_forall(`i:num`,body))) in
  let numeral = funpow lanes (fun t -> mk_comb(`SUC`,t)) `0` in
  prove(stmt,
    GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; rv32_compress_prefix; NSUM_CLAUSES_NUMSEG_LT];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) then MP_TAC th else failwith "induction") THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[rv32_compress_prefix; ARITH_RULE `m*SUC i=m*i+m`] THEN
    REWRITE_TAC[NSUM_LT_ADD; GSYM(NUM_REDUCE_CONV numeral); NSUM_CLAUSES_NUMSEG_LT; group] THEN
    CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    REWRITE_TAC(simple lanes) THEN
    MAP_EVERY (fun j ->
      let index = at(if j=0 then `lanes*i:num` else vsubst [mk_small_numeral j,`off:num`] `lanes*i+off:num`) in
      FIRST_ASSUM(MP_TAC o SPEC index) THEN ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_TAC]) (0--(lanes-1)) THEN
    REWRITE_TAC[EQ_ADD_LCANCEL] THEN ASM_SIMP_TAC[field; LEFT_ADD_DISTRIB; MULT_ASSOC; MULT_CLAUSES; EXP_ADD] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_EXP_CONV) THEN REWRITE_TAC[ADD_AC; MULT_AC]);;

let RV32_READ_PACKED_GROUP = prove
 (`!k (w:N word) (p:int32) (s:riscvstate). dimindex(:N) = 8*k /\
     (!j. j<k ==> read(memory :> bytes8(word_add p (word j))) s = word_subword w (8*j,8)) ==>
     read(memory :> bytes(p,k)) s = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT; READ_BYTES] THEN
  STRIP_TAC THEN TRANS_TAC EQ_TRANS `nsum {i | i<k} (\i. 2 EXP (8*i)*limb 8 (val(w:N word)) i)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[VAL_WORD_SUBWORD; DIMINDEX_8; ARITH_RULE `MIN 8 8=8`; limb];
    MATCH_MP_TAC DIGITSUM_WORKS_LIMB THEN ASM_MESON_TAC[VAL_BOUND]]);;

let RV32_PACKED_GROUP_EXTEND = prove
 (`!p:int32 k l s:riscvstate. read(memory :> bytes(p,k+l)) s =
     read(memory :> bytes(p,k)) s + 2 EXP (8*k) * read(memory :> bytes(word_add p (word k),l)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;
