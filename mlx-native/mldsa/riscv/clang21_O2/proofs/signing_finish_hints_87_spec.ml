(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_finish_hints_65_87.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_FINISH_HINTS  = assuming_proofs (fun () ->
  mldsa_sign_wide_finish_hints 8 64 75 0x1a160 0x1a120 0x14520 0x16520 0x16920 0x136fc 0x13744 4627
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_HINT_CALL
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_PACK_RETURN_TO_CLEAR);;
