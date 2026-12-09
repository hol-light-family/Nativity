(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_65_87_spec.ml";;

let mldsa_sign65_pack_hint_path  =
  mldsa_sign_wide_pack_hint_path 6 55 3248 (layout "mldsa65_pack_sig_h") 0xc2d4 0xc31c
    0xc350 0xc304 0xc388 0xc3d0
    MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_ROW_SCAN;;

let mldsa_sign87_pack_hint_path  =
  mldsa_sign_wide_pack_hint_path 8 75 4544 (layout "mldsa87_pack_sig_h") 0x10708 0x10754
    0x10788 0x1073c 0x107c0 0x10808
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_ROW_SCAN;;
