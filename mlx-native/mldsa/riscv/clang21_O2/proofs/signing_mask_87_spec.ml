(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_vec_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_larger_expand_mask.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_EXPAND_MASK  = assuming_proofs (fun () ->
  mldsa_signing_larger_expand_mask "sign_87_expand_mask" 0x13308 0x18520 0x13ce0 7 `S11`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_NONCE_CALL MLDSA_NATIVE_POLYVECL_UNIFORM_GAMMA1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
