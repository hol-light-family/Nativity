(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_spec.ml";;

let MLDSA_KEYPAIR_COMPUTE_LOCAL_SP = prove
 (MLDSA_KEYPAIR_COMPUTE_LOCAL_SP_STMT,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `word_add base (word 4736):int32` MLDSA_UNIFORM_LOCAL_SP) THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV]);;
