(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_domains_44_spec.ml";;

let MLDSA_SIGN44_NATIVE_PURE_MU = prove
 (MLDSA_SIGN44_NATIVE_PURE_MU_STMT,
  SIMP_TAC[rv32_mldsa44_native_sign;GSYM NOT_LE]);;

let MLDSA_SIGN44_NATIVE_PH_RESULT = prove
 (MLDSA_SIGN44_NATIVE_PH_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_domain_separation_prefix_length;rv32_mldsa44_native_prehash;
    mld_domain_separation_prefix;APPEND;GSYM APPEND_ASSOC;mld_prehash_valid] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status;APPEND;GSYM APPEND_ASSOC]) THEN ASM_ARITH_TAC);;

let MLDSA_SIGN44_NATIVE_XOF_RESULT = prove
 (MLDSA_SIGN44_NATIVE_XOF_RESULT_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_native_prehash;mld_domain_separation_prefix;APPEND;GSYM APPEND_ASSOC;ARITH] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status]);;
