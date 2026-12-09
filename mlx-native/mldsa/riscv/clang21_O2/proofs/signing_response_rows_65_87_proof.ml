(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_rows_65_87_spec.ml";;

let mldsa_sign65_z_rows  =
  mldsa_signing_z_rows 65 5 48 3309 524092 0xeb7c 0xee30
    (0x3020,0xf420,0xc120,0xbd20,0xe020) `S8` `S9` `S10` `S7` `S11`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_ROW_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_STORE_Z_AND_ADVANCE;;

let mldsa_sign87_z_rows  =
  mldsa_signing_z_rows 87 7 64 4627 524168 0x134a0 0x13754
    (0x4020,0x18520,0x14120,0x13d20,0x16920) `S7` `S8` `S9` `S6` `S3`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_ROW_AND_NORM_GATE MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_STORE_Z_AND_ADVANCE;;
