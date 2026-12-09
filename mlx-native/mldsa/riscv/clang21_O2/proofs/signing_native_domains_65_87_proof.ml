(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_domains_65_87_spec.ml";;

let MLDSA_SIGN65_NATIVE_PURE_MU,MLDSA_SIGN65_NATIVE_PH_RESULT,MLDSA_SIGN65_NATIVE_XOF_RESULT  =
  mldsa_sign_native_domains mldsa_sign65_native_model;;

let MLDSA_SIGN87_NATIVE_PURE_MU,MLDSA_SIGN87_NATIVE_PH_RESULT,MLDSA_SIGN87_NATIVE_XOF_RESULT  =
  mldsa_sign_native_domains mldsa_sign87_native_model;;
