(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_once_x4_spec.ml";;

let MLDSA_X4_ZERO_STATES = prove
 (MLDSA_X4_ZERO_STATES_STMT,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let MLDSA_SHAKE128X4_ABSORB_ONCE_SHORT_IMAGE_FULL  =
  mldsa_rv32_x4_absorb_once_short "mldsa_shake128x4_absorb_once"
    (layout "mldsa_shake128x4_absorb_once") 168;;

let MLDSA_SHAKE256X4_ABSORB_ONCE_SHORT_IMAGE_FULL  =
  mldsa_rv32_x4_absorb_once_short "mldsa_shake256x4_absorb_once"
    (layout "mldsa_shake256x4_absorb_once") 136;;
