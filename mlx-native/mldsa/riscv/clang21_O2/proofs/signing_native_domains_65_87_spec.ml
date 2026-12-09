(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_common_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_common_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_common_spec.ml";;

let mldsa_sign_native_domains model =
  let pure = prove(model(concl MLDSA_SIGNING_PURE_MU),
    SIMP_TAC[rv32_mldsa_native_pure;GSYM NOT_LE]) in
  let prehash = prove(model(concl MLDSA_SIGN_PH_RESULT),
    REPEAT GEN_TAC THEN REWRITE_TAC[mld_domain_separation_prefix_length;rv32_mldsa_native_prehash;
      mld_domain_separation_prefix;APPEND;GSYM APPEND_ASSOC;mld_prehash_valid] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status;APPEND;GSYM APPEND_ASSOC]) THEN
    ASM_ARITH_TAC) in
  let shake = prove(model(concl MLDSA_SIGN_XOF_RESULT),
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_native_prehash;mld_domain_separation_prefix;
      APPEND;GSYM APPEND_ASSOC;ARITH] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[mld_sign_status]) in
  pure,prehash,shake;;

let MLDSA_SIGN65_NATIVE_PURE_MU,MLDSA_SIGN65_NATIVE_PH_RESULT,MLDSA_SIGN65_NATIVE_XOF_RESULT  = assuming_proofs (fun () ->
  mldsa_sign_native_domains mldsa_sign65_native_model);;

let MLDSA_SIGN87_NATIVE_PURE_MU,MLDSA_SIGN87_NATIVE_PH_RESULT,MLDSA_SIGN87_NATIVE_XOF_RESULT  = assuming_proofs (fun () ->
  mldsa_sign_native_domains mldsa_sign87_native_model);;
