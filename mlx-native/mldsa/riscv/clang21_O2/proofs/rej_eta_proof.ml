(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_spec.ml";;

let MLDSA_ETA_LOW = prove
 (MLDSA_ETA_LOW_STMT,
  REWRITE_TAC[mld_rej_eta_nibble;EVEN_MULT;ARITH_EVEN;ARITH_RULE `(2*j) DIV 2 = j`]);;

let MLDSA_ETA_LOW_VALID2 = prove
 (MLDSA_ETA_LOW_VALID2_STMT,
  GEN_TAC THEN REWRITE_TAC[mld_rej_eta_valid] THEN
  SUBGOAL_THEN `val (word 15:int32) = 15` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
   [CONV_TAC WORD_REDUCE_CONV;REWRITE_TAC[GSYM word_ult] THEN BITBLAST_TAC]);;

let MLDSA_ETA_LOW_COEFF2 = prove
 (MLDSA_ETA_LOW_COEFF2_STMT,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;mld_rej_eta_coeff] THEN BITBLAST_TAC);;

let MLDSA_ETA4_VALID = prove
 (MLDSA_ETA4_VALID_STMT,
  REWRITE_TAC[mld_rej_eta_valid; ARITH; ARITH_RULE `n<9 <=> ~(8<n)`]);;

let MLDSA_ETA4_COEFF = prove
 (MLDSA_ETA4_COEFF_STMT,
  REWRITE_TAC[mld_rej_eta_coeff;ARITH]);;

let MLDSA44_ETA_FIRST_LOW_NIBBLE  =
  mldsa_eta_low_rule 44 0x80c4 2;;

let MLDSA65_ETA_FIRST_LOW_NIBBLE  =
  mldsa_eta_low_rule 65 0xc798 4;;

let MLDSA87_ETA_FIRST_LOW_NIBBLE  =
  mldsa_eta_low_rule 87 0x10bd0 2;;

let MLDSA_ETA_HIGH = prove
 (MLDSA_ETA_HIGH_STMT,
  REWRITE_TAC[mld_rej_eta_nibble;EVEN_ADD;EVEN_MULT;ARITH_EVEN;
              ARITH_RULE `(2*j+1) DIV 2 = j`]);;

let MLDSA_ETA_HIGH_VALID2 = prove
 (MLDSA_ETA_HIGH_VALID2_STMT,
  GEN_TAC THEN REWRITE_TAC[mld_rej_eta_valid] THEN
  SUBGOAL_THEN `val (word 15:int32) = 15` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
   [CONV_TAC WORD_REDUCE_CONV;REWRITE_TAC[GSYM word_ult] THEN BITBLAST_TAC]);;

let MLDSA_ETA_HIGH_VALID4 = prove
 (MLDSA_ETA_HIGH_VALID4_STMT,
  GEN_TAC THEN REWRITE_TAC[mld_rej_eta_valid;ARITH] THEN
  SUBGOAL_THEN `val (word 9:int32) = 9 /\ val (word 143:byte) = 143`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(CONJUNCT1 th)] THEN
               GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM(CONJUNCT2 th)]) THENL
   [CONV_TAC WORD_REDUCE_CONV;REWRITE_TAC[GSYM word_ult] THEN BITBLAST_TAC]);;

let MLDSA_ETA_HIGH_COEFF2 = prove
 (MLDSA_ETA_HIGH_COEFF2_STMT,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;mld_rej_eta_coeff] THEN BITBLAST_TAC);;

let MLDSA44_ETA_FIRST_HIGH_NIBBLE  =
  mldsa_eta_high_rule 44 0x80f8 2;;

let MLDSA65_ETA_FIRST_HIGH_NIBBLE  =
  mldsa_eta_high_rule 65 0xc7b8 4;;

let MLDSA87_ETA_FIRST_HIGH_NIBBLE  =
  mldsa_eta_high_rule 87 0x10c04 2;;
