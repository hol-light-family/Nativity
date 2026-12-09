(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_lists_65_87_spec.ml";;

let MLDSA_SIGN65_FIPS_LIST_RESULT  =
  mldsa_sign_wide_fips_lists 5 6 4032 3309 4 768 8 `mldsa65` mld_sign_ok_65 mld_sign_sig_65
  MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_LOOP_FIPS204_RESULT MLDSA_SIGN65_DECLASS_OK;;

let MLDSA_SIGN87_FIPS_LIST_RESULT  =
  mldsa_sign_wide_fips_lists 7 8 4896 4627 3 800 4 `mldsa87` mld_sign_ok_87 mld_sign_sig_87
  MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_LOOP_FIPS204_RESULT MLDSA_SIGN87_DECLASS_OK;;
