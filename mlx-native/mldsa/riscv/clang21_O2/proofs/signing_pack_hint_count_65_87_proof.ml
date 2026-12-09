(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_count_65_87_spec.ml";;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_COUNT  =
  mldsa_signing_hint_count "sign_hint_count_65" 0xc374 0xc340 0xc388 55;;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_COUNT  =
  mldsa_signing_hint_count "sign_hint_count_87" 0x107ac 0x10778 0x107c0 75;;

let MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_NEXT  =
  mldsa_signing_hint_next "sign_hint_next_65" 0xc340 0xc350 0xc304;;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_NEXT  =
  mldsa_signing_hint_next "sign_hint_next_87" 0x10778 0x10788 0x1073c;;
