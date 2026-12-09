(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_z_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_ROW_AND_NORM_GATE  =
  mldsa_signing_larger_z "sign_z_row_65" 0xeb98 0xbd20 0xe020 0xc120 524092 0xee30
    `S9` `S10` `S7` MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_NORM_GATE;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROW_AND_NORM_GATE  =
  mldsa_signing_larger_z "sign_z_row_87" 0x134bc 0x13d20 0x16920 0x14120 524168 0x13754
    `S8` `S9` `S6` MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_NORM_GATE;;
