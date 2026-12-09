(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;

(* Arithmetic between the coefficient load and the shifts which pack its
   rounded field. The wider reciprocals use the high half of an unsigned
   product, sign correction and, for 11 bits, a nonzero high multiplier. *)

let rv32_compress_format = function
  | 1 -> "mlkem_poly_tomsg",8,1,1290168
  | 4 -> "mlkem_poly_compress_d4",8,4,1290160
  | 5 -> "mlkem_poly_compress_d5",8,5,1290176
  | 10 -> "mlkem_poly_compress_d10",4,5,0x9d7dbc00
  | 11 -> "mlkem_poly_compress_d11",8,11,0x3afb7800
  | _ -> failwith "rv32_compress_format";;

let rv32_compress_field_terms bits =
  let _,lanes,stride,multiplier = rv32_compress_format bits in
  let positions = ["bits",bits; "scale",1 lsl (bits+1); "fields",1 lsl bits;
    "shift",(if bits<=5 then 32-bits else 1); "recip",multiplier;
    "bias",(if bits<=5 then 1 lsl (31-bits) else 1);
    "groups",256/lanes; "lanes",lanes; "stride",stride; "advance",2*lanes;
    "r_bias",(if bits=1 then 0 else (stride-1)/2); "packed",32*bits] in
  vsubst(map (fun (name,n) -> mk_small_numeral n,mk_var(name,`:num`)) positions);;

let rv32_compress_raw bits y =
  let sy = `word_sx (y:int16):int32` in
  let hi = `riscv_mulhu (word_sx (y:int16)) (word recip)`
  and sign = `word_mul (word_ishr (word_sx (y:int16):int32) 31) (word recip)` in
  let raw = if bits<=5 then `word_add (word_mul (word_sx (y:int16)) (word recip)) (word bias):int32`
    else if bits=10 then vsubst [hi,`hi:int32`;sign,`sg:int32`]
      `word_add (word_add hi (word 1)) sg:int32`
    else vsubst [hi,`hi:int32`;sy,`sy:int32`;sign,`sg:int32`]
      `word_add (word_add (word_add hi (word_mul sy (word 1))) sg) (word 1):int32` in
  rv32_compress_field_terms bits (vsubst [y,`y:int16`] raw);;

let rv32_compress_slice bits raw =
  let slice = inst [mk_finty(Num.num_of_int bits),`:N`] `word_subword (t:int32) (shift,bits):N word` in
  rv32_compress_field_terms bits (vsubst [raw,`t:int32`] slice);;

let RV32_COMPRESS_FIELD_RULE bits =
  let at = rv32_compress_field_terms bits in
  let value y = mk_icomb(`val:N word->num`,rv32_compress_slice bits (rv32_compress_raw bits y)) in
  let result y = at(vsubst [y,`y:int16`] `((scale*val(y:int16)+3329) DIV 6658) MOD fields`) in
  let numcase = prove(mk_forall(`v:num`,mk_imp(`v<3329`,mk_eq(value `word v:int16`,
    at `((scale*v+3329) DIV 6658) MOD fields`))),
    REWRITE_TAC[riscv_mulhu] THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))) in
  prove(mk_forall(`y:int16`,mk_imp(`val(y:int16)<3329`,mk_eq(value `y:int16`,result `y:int16`))),
    GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `val(y:int16)` numcase) THEN ASM_REWRITE_TAC[WORD_VAL]);;
