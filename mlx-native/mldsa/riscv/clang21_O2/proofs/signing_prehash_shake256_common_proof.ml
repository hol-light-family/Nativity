(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_common_spec.ml";;

let MLDSA_SIGN_XOF_RESULT = prove
 (MLDSA_SIGN_XOF_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[hash_mldsa_sign; rv32_mldsa_mu; mld_domain_separation_prefix;
     mldsa_sign_internal; APPEND; GSYM APPEND_ASSOC; ARITH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status]);;
