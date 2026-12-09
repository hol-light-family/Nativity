(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_ntt_spec.ml";;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct (layout "mldsa_poly_invntt_tomont") `mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  mldsa_rv32_transform_full (layout "mldsa_poly_invntt_tomont") `mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  mldsa_rv32_transform_safe (layout "mldsa_poly_invntt_tomont") `mld_poly_invntt_tomont`;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/invntt_layer_spec.ml";;

needs "lib/riscv/full.ml";;

needs "mldsa/riscv/clang21_O2/proofs/invntt_scale_spec.ml";;

let RV32_MLD_INVNTT_BLOCK_BOUNDS_STMT =
 `!a zt pc start len k.
      start + 2*len <= 256 /\ k < 256 ==>
      memaccess_inbounds (rv32_mld_invntt_block_events a zt pc start len k) [a,1024; zt,1024] [a,1024]`;;

let RV32_MLD_INVNTT_BLOCK_BOUNDS = assume_spec RV32_MLD_INVNTT_BLOCK_BOUNDS_STMT;;

let RV32_MLD_INVNTT_LAYER_BOUNDS  = assuming_proofs (fun () ->
  map (fun stage ->
  let at = mld_invntt_layer_terms stage in
  prove (at `!a zt pc. memaccess_inbounds (rv32_mld_invntt_layer_events a zt pc width count)
                          [a,1024; zt,1024] [a,1024]`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mld_invntt_layer_events] THEN
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `b:num` THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RV32_MLD_INVNTT_BLOCK_BOUNDS THEN ASM_ARITH_TAC)) (0--7));;

let rv32_mld_invntt_trace =
  let pass stage =
    let at = mld_invntt_layer_terms stage in
    let jump = if stage=7 then `EventJump(word(pc+0x70d4),word(pc+0x70d8):int32,F)`
               else `EventJump(word(pc+0x70d4),word(pc+0x7020):int32,T)` in
    list_mk_icomb "CONS" [jump; at `rv32_mld_invntt_layer_events a (word(pc + rodata_mld_zetas)) pc width count`] in
  let exit = `[EventJump(word(pc+0x7158),ra:int32,T);
               EventLoad(word_add sp (word 8):int32,4); EventLoad(word_add sp (word 12),4); EventLoad(word_add sp (word 16),4);
               EventLoad(word_add sp (word 20),4); EventLoad(word_add sp (word 24),4);
               EventLoad(word_add sp (word 28),4); EventLoad(word_add sp (word 32),4);
               EventLoad(word_add sp (word 36),4); EventLoad(word_add sp (word 40),4); EventLoad(word_add sp (word 44),4)]` in
  let enter = `[EventStore(word_add sp (word 8):int32,4); EventStore(word_add sp (word 12),4); EventStore(word_add sp (word 16),4);
               EventStore(word_add sp (word 20),4); EventStore(word_add sp (word 24),4);
               EventStore(word_add sp (word 28),4); EventStore(word_add sp (word 32),4);
               EventStore(word_add sp (word 36),4); EventStore(word_add sp (word 40),4); EventStore(word_add sp (word 44),4)]` in
  let parts = mk_list(exit::`ENUMERATEL 256 (rv32_mld_invntt_scale_events a pc)`::rev(map pass (0--7))@[enter],type_of exit) in
  list_mk_abs([`a:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    vsubst [parts,`parts:((32 address_uarch_event)list)list`]
           `ITLIST APPEND parts []:(32 address_uarch_event)list`);;

let RV32_MLD_INVNTT_PASS_TAC stage =
  let at = mld_invntt_layer_terms stage and n = 20 + 11 * stage in
  let state = mk_var("s" ^ string_of_int(n+8),`:riscvstate`) in
  let current = vsubst [state,`s:riscvstate`] `read events s` in
  let transform = CONV_RULE NUM_REDUCE_CONV
     (SPEC (mk_small_numeral stage) (GEN `n:num` (CONJUNCT2 mld_invntt_layers))) in
  let next = REWRITE_RULE[CONJUNCT1 mld_invntt_layers] (CONV_RULE (ONCE_DEPTH_CONV NUM_SUC_CONV) transform) in
  RV32_IMAGE_STEPS_TAC RV32_MLDSA_INVNTT_EXEC ((n+1)--(n+8)) THEN
  MP_TAC(SPECL [current; `a:int32`; `word(pc + rodata_mld_zetas):int32`; `pc:num`;
                at `mld_invntt_layers stage (x:num->int32)`] (el stage RV32_MLD_INVNTT_LAYERS)) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[WORD_ADD] THEN REPEAT CONJ_TAC THEN
   ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT1 mld_invntt_layers] THEN
  CONV_TAC (DEPTH_CONV NUM_MULT_CONV THENC DEPTH_CONV NUM_SUB_CONV) THEN
  RISCV_BIGSTEP_TAC RV32_MLDSA_INVNTT_EXEC ("s" ^ string_of_int(n+9)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM next]) THEN
  RV32_IMAGE_STEPS_TAC RV32_MLDSA_INVNTT_EXEC ((n+10)--(n+11));;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
