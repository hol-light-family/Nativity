(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_common_spec.ml";;

let MLDSA_SIGN_PH_LENGTH = prove
 (MLDSA_SIGN_PH_LENGTH_STMT,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `mld_prehash_length h <= 64` ASSUME_TAC THENL
   [REWRITE_TAC[mld_prehash_length] THEN REPEAT COND_CASES_TAC THEN ARITH_TAC;
    REWRITE_TAC[mld_domain_separation_prefix_length; mld_prehash_valid] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let MLDSA_SIGN_PH_RESULT = prove
 (MLDSA_SIGN_PH_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_domain_separation_prefix_length; hash_mldsa_sign;
    mldsa_sign_internal; rv32_mldsa_mu; mld_domain_separation_prefix; APPEND;
    GSYM APPEND_ASSOC; mld_sign_status; mld_prehash_valid] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status; APPEND; GSYM APPEND_ASSOC]) THEN ASM_ARITH_TAC);;
