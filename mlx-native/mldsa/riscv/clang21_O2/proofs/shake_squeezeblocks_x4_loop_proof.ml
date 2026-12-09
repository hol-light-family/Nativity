(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_loop_spec.ml";;

let MLDSA_X4_SQUEEZE_BLOCKS_STEP = prove
 (MLDSA_X4_SQUEEZE_BLOCKS_STEP_STMT,
  REWRITE_TAC[mldsa_rv32_squeeze_blocks;GSYM ADD1;NSUM_CLAUSES_NUMSEG_LT;keccak_squeeze;MULT_ASSOC]);;

let MLDSA_X4_OUTPUT_SIZE = prove
 (MLDSA_X4_OUTPUT_SIZE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN MATCH_MP_TAC NONOVERLAPPING_IMP_SMALL_RIGHT THEN
  MAP_EVERY EXISTS_TAC [`val(a:int32)`;`800`;`val(p:int32)`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let MLDSA_SHAKE128X4_SQUEEZE_LOOP  =
  mldsa_rv32_squeezeblocks_x4_loop 168 0x4c2c;;

let MLDSA_SHAKE256X4_SQUEEZE_LOOP  =
  mldsa_rv32_squeezeblocks_x4_loop 136 0x4d94;;
