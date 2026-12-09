(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_unpack_44_spec.ml";;

let MLDSA_SIGNING_GAMMA1_READ_BLOCKS = prove
 (MLDSA_SIGNING_GAMMA1_READ_BLOCKS_STMT,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GSYM MLDSA_SIGNING_GAMMA1_STREAM_BYTE;ARITH_RULE `j<576 ==> j<680`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(SPECL [`a:int32`;`680`;
    `mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5`] READ_MEMORY_BYTES8_OF_NUM) THEN ASM_ARITH_TAC);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK = prove
 (MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_UNPACK_STMT,
  let exec = MLDSA_SIGNING_EXEC "sign_gamma1_unpack" (0x87f4,0x8834) in
  let lanes = DEPTH_CONV (fun t -> if is_forall t && rand(lhand(snd(dest_forall t))) = `4`
                                then EXPAND_CASES_CONV t else failwith "not a lane quantifier") in
  let n = mk_small_numeral in
  let lane i = vsubst[n i,`lane:num`;n(1216+704*i),`off:num`] in
  let one i =
    let j=5*i in
    let msg=lane i `seed+2 EXP 512*val((nonce:num->int16) lane)` in
    let p=lane i `word_add sp (word off):int32` in
    RV32_IMAGE_STEPS_TAC exec ((j+1)--(j+3)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_polyz_unpack):int32` (j+4) THEN
    FIRST_ASSUM(fun th -> let h=MATCH_MP (SPECL [mk_var("s"^string_of_int(j+4),`:riscvstate`);p;msg] MLDSA_SIGNING_GAMMA1_READ_BLOCKS) th in
      ASSUME_TAC h) THEN
    USE_THEN "unpack" (fun h -> RV32_IMAGE_CALL_TAC exec MLDSA44_POLYZ_UNPACK_SEGMENT_CODE h
      [`read events s`;mk_var("p"^string_of_int i,`:int32`);p;list_mk_icomb "mld_shake256_stream" [`66`;msg];`pc + mldsa44_polyz_unpack`;`read RA s`] (j+5)) in
  X_CHOOSE_THEN `trace:int32->int32->num->int32->(32 address_uarch_event)list` (LABEL_TAC "unpack")
     MLDSA44_POLYZ_UNPACK_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN CONV_TAC lanes THEN
  REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MAP_EVERY(fun i -> ABBREV_TAC(mk_eq(mk_var("p"^string_of_int i,`:int32`),lane i `(d:num->int32) lane`))) (0--3) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_poly_uniform_gamma1_17] THEN
  CONV_TAC(DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
  MLDSA_SPONGE_INIT_TAC [] THEN EVERY(map one (0--3)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
