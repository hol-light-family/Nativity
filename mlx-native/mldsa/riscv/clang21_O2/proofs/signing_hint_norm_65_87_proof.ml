(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_norm_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_AND_NORM_GATE  =
  mldsa_signing_larger_hint_norm "sign_r0_row_65" true 0xeca4 0xe020 0xc120 `S10` `S9` 261692 0xee24
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_NORM_GATE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_AND_NORM_GATE  =
  mldsa_signing_larger_hint_norm "sign_ct0_row_65" false 0xed2c 0xe020 0xc120 `S8` `S9` 261888 0xee24
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_NORM_GATE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_AND_NORM_GATE  =
  mldsa_signing_larger_hint_norm "sign_r0_row_87" true 0x135c8 0x16920 0x14120 `S9` `S8` 261768 0x13748
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_NORM_GATE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_AND_NORM_GATE  =
  mldsa_signing_larger_hint_norm "sign_ct0_row_87" false 0x13650 0x16920 0x14120 `S7` `S8` 261888 0x13748
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_NORM_GATE;;
