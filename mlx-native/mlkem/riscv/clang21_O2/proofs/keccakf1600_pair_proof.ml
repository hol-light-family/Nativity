(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_slice_spec.ml";;

let RV32_KECCAK_PAIR_LOADED =
  let mc = rv32im_mlkem_multilevel_O2_mlkem_keccakf1600_permute_mc in
  let segment = RISCV_SEGMENT_CODE_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
                  mc (layout_range "mlkem_keccakf1600_permute") in
  let s = `s:riscvstate` and pc = `pc:num` in
  let fn = SPECL [s;pc] segment in
  let slice = ISPECL [s; lhand(rand(concl fn)); lhs(concl mc); `412`; `5408`]
                aligned_bytes_loaded_sub_list in
  let load = REWRITE_RULE[EQT_ELIM(DIVIDES_CONV `4 divides 412`);GSYM WORD_ADD;
                          GSYM ADD_ASSOC; ARITH_RULE `0x6bc4+412=0x6d60`] slice in
  GENL [s;pc] (IMP_TRANS fn load);;

let RV32_KECCAK_PAIR = prove
 (RV32_KECCAK_PAIR_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`pc+0x6d60`,`pc:num`] (SPEC_ALL RV32_KECCAK_PAIR_SLICE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;
    REWRITE_TAC[GSYM ADD_ASSOC;ARITH_RULE `0x6d60+5408=0x8280`] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_PRECONDITION_THM)) THEN
    SIMP_TAC[RV32_KECCAK_PAIR_LOADED]]);;
