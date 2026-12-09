(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_call_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_HINT_CALL  =
  mldsa_sign_wide_pack_call "sign_pack_hint_call_65" 0xedd8 (layout "mldsa65_pack_sig_c")
    (layout "mldsa65_pack_sig_h") 0xee20 48 0x10820 0xc520 0xdd20 0xe020
    MLDSA_NATIVE_PACK_SIG_C_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_HINT_CALL  =
  mldsa_sign_wide_pack_call "sign_pack_hint_call_87" 0x136fc (layout "mldsa87_pack_sig_c")
    (layout "mldsa87_pack_sig_h") 0x13744 64 0x1a120 0x14520 0x16520 0x16920
    MLDSA_NATIVE_PACK_SIG_C_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_RETURN_TO_CLEAR  =
  mldsa_sign_wide_pack_return "sign_pack_return_65" 0xee20 `S7`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_RETURN_TO_CLEAR  =
  mldsa_sign_wide_pack_return "sign_pack_return_87" 0x13744 `S6`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_RESET_MU  =
  mldsa_sign_wide_reset_mu "sign_reset_mu_65" 0xee24 0xbca0 `S6`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_RESET_MU  =
  mldsa_sign_wide_reset_mu "sign_reset_mu_87" 0x13748 0x13ca0 `S10`;;
