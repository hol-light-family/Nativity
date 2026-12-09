(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_larger_commitment.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL  = assuming_proofs (fun () ->
  mldsa_signing_larger_commitment 6 5 0xe9e4 (layout "mldsa65_poly_challenge")
    (layout "mldsa65_polyvec_matrix_pointwise_montgomery_yvec_eager",
    layout "mldsa65_polyveck_caddq",layout "mldsa65_polyveck_decompose_pack_w1")
    (0x4420,0xbce0,0xc120,0xc520,0xdd20,0xe020,0xf420,0x10820) `S6` `S3`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_EXPAND_MASK
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_CADDQ_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_HASH_CHALLENGE_CALL);;
