(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hint_advance_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HINT_ROW_ADVANCE  =
  map (mldsa_signing_advance_hint_row "sign_hint_advance_65" 6 0xedac 0xeca4 0xc520 0x1820 0xe020
    `S6` `S9` `S10` `S8`) (0--5);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HINT_ROW_ADVANCE  =
  map (mldsa_signing_advance_hint_row "sign_hint_advance_87" 8 0x136d0 0x135c8 0x14520 0x2020 0x16920
    `S10` `S8` `S9` `S7`) (0--7);;
