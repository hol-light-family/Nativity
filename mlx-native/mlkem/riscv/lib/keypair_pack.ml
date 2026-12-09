(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "mlkem/riscv/lib/random_wrapper.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;

let rv32_keypair_call_args functional args = if functional then args else `read events s`::args;;

let RV32_KEYPAIR_IMAGE_GOT_TAC reads got n =
  let state = mk_var("s"^string_of_int n,`:riscvstate`) in
  RISCV_RESTORE_IMAGE_TAC reads state THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP got);;

let RV32_KEYPAIR_IMAGE_COPY_TAC reads got ?(functional=false) ?(safe=false) exec length value call =
  RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` call THEN
  RV32_KEYPAIR_IMAGE_GOT_TAC reads got call THEN
  RV32_RANDOM_CALL_TAC exec "copy"
    (rv32_keypair_call_args functional ([`pc:num`; `read A0 s`; `read A1 s`; length] @ (if safe then [] else [value]) @ [`read RA s`])) (call+1);;

let RV32_KEYPAIR_IMAGE_PACK_TAC reads got ?(functional=false) ?(safe=false) exec k subst lengths sp first =
  let extra = if k=2 then 0 else 1 in
  let pkbytes = vsubst subst `FST(kpke_keygen params d)` in
  let call = first+9+extra and norm =
    CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] in
  RV32_IMAGE_STEPS_TAC exec (first--(first+3)) THEN
  RV32_KEYPAIR_IMAGE_COPY_TAC reads got ~functional ~safe exec (vsubst subst `word pksize:int32`)
    (mk_comb(`num_of_bytelist`,pkbytes)) (first+4) THEN
  RV32_IMAGE_STEPS_TAC exec ((first+6)--call) THEN
  RV32_JALR_STEP_TAC exec `word(pc+mlkem_sha3_256):int32` (call+1) THEN
  RULE_ASSUM_TAC norm THEN
  RISCV_RESTORE_IMAGE_TAC reads
    (mk_var("s"^string_of_int(call+1),`:riscvstate`)) THEN
  RV32_RANDOM_CALL_TAC ~simps:[lengths] exec "hash"
    (rv32_keypair_call_args functional [`read A0 s`; `pk:int32`; (if safe then vsubst subst `pksize:num` else pkbytes); `pc:num`;
     `val(mc:int32)`; `val(mr:int32)`; sp; `read RA s`]) (call+2) THEN
  RV32_IMAGE_STEPS_TAC exec ((call+3)--(call+6)) THEN RULE_ASSUM_TAC norm THEN
  RV32_KEYPAIR_IMAGE_COPY_TAC reads got ~functional ~safe exec `word 32:int32` `num_of_bytelist (z:byte list)` (call+7);;

let RV32_KEYPAIR_SERIALIZE_TAC k params lengths =
  let pre = 384*k and size = 384*k+32 in
  let split n m = SYM(NUM_ADD_CONV(mk_binop `(+):num->num->num`
                    (mk_small_numeral n) (mk_small_numeral m))) in
  ASM_REWRITE_TAC[params; MLKEM_KEYGEN_PAIR] THEN
  REWRITE_TAC[GSYM params; FIPS203_NUM_OF_BYTELIST_APPEND; lengths; mlkem_h; LENGTH_SHA3_256] THEN
  REWRITE_TAC[split pre (size+64); split size 64; split 32 32;
              READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];;

let RV32_KEYPAIR_LENGTHS subst params =
  prove(vsubst subst
      `!d. LENGTH(FST(kpke_keygen params d)) = pksize /\ LENGTH(SND(kpke_keygen params d)) = pre`,
      REWRITE_TAC[params; KPKE_KEYGEN_LENGTHS] THEN CONV_TAC NUM_REDUCE_CONV);;
