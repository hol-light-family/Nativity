(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_reached_65_87_spec.ml";;

let MLDSA_SIGN65_NATTEMPTS,MLDSA_SIGN65_REACHED_RELEASE,MLDSA_SIGN65_LAST_SIGNATURE,MLDSA_SIGN65_REACHED_TAG  =
  mldsa_sign_wide_reached 13106 18 48 mld_sign_declass_65 mld_sign_ok_65 mld_sign_sig_65 MLDSA_SIGN65_REJECT_ORDER;;

let MLDSA_SIGN87_NATTEMPTS,MLDSA_SIGN87_REACHED_RELEASE,MLDSA_SIGN87_LAST_SIGNATURE,MLDSA_SIGN87_REACHED_TAG  =
  mldsa_sign_wide_reached 9361 24 64 mld_sign_declass_87 mld_sign_ok_87 mld_sign_sig_87 MLDSA_SIGN87_REJECT_ORDER;;
