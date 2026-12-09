(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_row_arithmetic_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC = prove
 (MLDSA_VERIFY_INTERNAL_44_ROW_ARITHMETIC_STMT,
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let t1 = `word_add sp (word 0x20):int32`
  and w = `word_add sp (word 0x420):int32`
  and c = `word_add sp (word 0x4820):int32` in
  let unpacked = `mld_polyt1_unpack (\k. key(32+320*row+k))` in
  let shifted = mk_comb(`mld_poly_shiftl`,unpacked) in
  let transformed = mk_comb(`mld_poly_ntt`,shifted) in
  let product = list_mk_comb(`mld_poly_pointwise_montgomery`,[transformed;`cphat:num->int32`]) in
  let difference = list_mk_comb(`mld_poly_sub`,[`dot:num->int32`;product]) in
  let reduced = mk_comb(`mld_poly_reduce`,difference) in
  let inverse = mk_comb(`mld_poly_invntt_tomont`,reduced) in
  let select (name,th) =
    let th = th in
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let call name target first n args =
    RV32_IMAGE_STEPS_TAC exec (first--(first+n-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral target,`target:num`] `word(pc+target):int32`) (first+n) THEN
    MLDSA_SPONGE_CALL_TAC exec name (`read events s`::args) (first+n+1) in
  let imports = [`cp:num`;`ms:num`;`rb:num`] in
  let leaf args = args @ [`pc:num`;`read RA s`] @ imports in
  let ntt args = args @ [`pc:num`] @ imports @ [`sp:int32`;`read RA s`] in
  MAP_EVERY select
   ["shiftl",MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "ntt",MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "pointwise",MLDSA_NATIVE_POLY_POINTWISE_MONTGOMERY_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "sub",MLDSA_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "reduce",MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "invntt",MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    "caddq",MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC (SPECL [t1;`pk:int32`;`row:num`;`pc:num`;`word(pc+0xb36c):int32`]
    MLDSA_NATIVE_UNPACK_PK_T1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_THEN `pk_events:(32 address_uarch_event)list` (LABEL_TAC "decode")) THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC [] THEN
  RV32_IMAGE_STEPS_TAC exec (1--4) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa44_unpack_pk_t1):int32` 5 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s5:riscvstate` THEN
  REMOVE_THEN "decode" (MP_TAC o SPECL (`read events s5`::`key:num->byte`::imports)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec "s6" THEN
  call "shiftl" (layout "mldsa_poly_shiftl") 7 2 (leaf [t1;unpacked]) THEN
  call "ntt" (layout "mldsa_poly_ntt") 11 2 (ntt [t1;shifted]) THEN
  call "pointwise" (layout "mldsa_poly_pointwise_montgomery") 15 5 (leaf [t1;c;
    transformed;`cphat:num->int32`]) THEN
  call "sub" (layout "mldsa_poly_sub") 22 3 (leaf [w;t1;`dot:num->int32`;product]) THEN
  call "reduce" (layout "mldsa_poly_reduce") 27 2 (leaf [w;difference]) THEN
  call "invntt" (layout "mldsa_poly_invntt_tomont") 31 2 (ntt [w;reduced]) THEN
  call "caddq" (layout "mldsa_poly_caddq") 35 2 (leaf [w;inverse]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
