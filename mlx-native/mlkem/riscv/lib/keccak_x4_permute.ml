(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/keccak_xor.ml";;
needs "mlkem/riscv/lib/polyvec_calls.ml";;
needs "lib/riscv/image_lift.ml";;

let RV32_KECCAK_FORALL_FOUR = prove
 (`!p:num->bool. (!j. j < 4 ==> p j) <=> p 0 /\ p 1 /\ p 2 /\ p 3`,
  GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REFL_TAC);;

let rv32_keccak_x4_permute_statement image =
  vsubst[image,`image:num->num->num->num->(int32#byte list)list`]
 `?f. !e a (x:num->1600 word) pc mc mf mr sp ra.
   aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
   aligned 16 sp /\ aligned 4 ra /\ aligned 4 a /\
   PAIRWISE nonoverlapping [a,800;word_sub sp (word 304),304;word pc,libmlkem_size]
   ==> ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) ((image:num->num->num->num->(int32#byte list)list) pc mc mf mr) /\
          read PC s = word(pc+mlkem_keccakf1600x4_permute) /\ read SP s = sp /\ read RA s = ra /\
          C_ARGUMENTS [a] s /\ (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = x j) /\
          read events s = e)
     (\s. read PC s = ra /\
          (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = keccak_f1600(x j)) /\
          (?es. read events s = APPEND es e /\ es = f a pc (word_sub sp (word 304)) ra /\
                memaccess_inbounds es [a,800;word_sub sp (word 304),304;word(pc+rodata_mlk_KeccakF_RoundConstants),192]
                                      [a,800;word_sub sp (word 304),304]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(a,800);memory :> bytes(word_sub sp (word 304),304)])`;;

(* The last permutation is a tail call after the wrapper restores SP. *)
let rv32_keccak_x4_permute_rule image exec loaded reads scalar =
  let full = REWRITE_RULE[KECCAK_READ_STATE]
    scalar in
  let wrapper = "mlkem_keccakf1600x4_permute" and callee = "mlkem_keccakf1600_permute" in
  let sites = [20;32;44;68] in
  let trace = rv32_polyvec_trace ~frame:288 full wrapper callee sites [`a:int32`,200] [8;12] in
  let normalize = WORD_RULE
    `word_sub (word_add sp (word 288)) (word 288):int32 = sp /\
     word_sub (word_add sp (word 304)) (word 288):int32 = word_add sp (word 16)` in
  prove(rv32_keccak_x4_permute_statement image,
    X_CHOOSE_THEN `f:int32->num->int32->int32->(32 address_uarch_event)list` (LABEL_TAC "callee") full THEN
    EXISTS_TAC trace THEN MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;
      `x:num->1600 word`;`pc:num`;`mc:num`;`mf:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC 304 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[KECCAK_READ_STATE;RV32_KECCAK_FORALL_FOUR;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALL;
                NONOVERLAPPING_CLAUSES] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN
    REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_PRESERVED_TAC "saved_s0" `S0` THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP loaded
      (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC reads THEN
    RV32_POLYVEC_IMAGE_STEPS_TAC reads exec (layout callee) sites (fun j ->
      [`read events s`;`read A0 s`;mk_comb(`x:num->1600 word`,mk_small_numeral j);
       `pc:num`;`mc:num`;`mf:num`;`mr:num`;`read SP s`;`read RA s`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[normalize]) THEN REWRITE_TAC[normalize] THEN
    CONJ_TAC THENL [MLKEM_VEC2_BYTES_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;
