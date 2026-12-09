(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

let MLDSA_UNIFORM_LOCAL_SP = prove
 (MLDSA_UNIFORM_LOCAL_SP_STMT,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
   `word_and base (word 15):int32=word 0 ==>
    word_and (word_add base (word 352)) (word 4294967264)=word_add base (word 352) \/
    word_and (word_add base (word 352)) (word 4294967264)=word_add base (word 336)`) THEN
  UNDISCH_TAC `aligned 16 (base:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(ISPECL [`base:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;
