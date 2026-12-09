(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_65_87.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_FINISH_HINTS  = assuming_proofs (fun () ->
  mldsa_sign_wide_finish_hints 6 48 55 0x10850 0x10820 0xc520 0xdd20 0xe020 0xedd8 0xee20 3309
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_HINT_CALL
    MLDSA_NATIVE_PACK_SIG_H_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_PACK_RETURN_TO_CLEAR);;
