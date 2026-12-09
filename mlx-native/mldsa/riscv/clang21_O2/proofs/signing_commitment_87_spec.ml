(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_y_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_larger_commitment.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_TO_CHALLENGE_CALL  = assuming_proofs (fun () ->
  mldsa_signing_larger_commitment 8 7 0x13308 (layout "mldsa87_poly_challenge")
    (layout "mldsa87_polyvec_matrix_pointwise_montgomery_yvec_eager",
    layout "mldsa87_polyveck_caddq",layout "mldsa87_polyveck_decompose_pack_w1")
    (0x5c20,0x13ce0,0x14120,0x14520,0x16520,0x16920,0x18520,0x1a120) `S10` `S11`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_EXPAND_MASK
    MLDSA_NATIVE_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_YVEC_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_CADDQ_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_HASH_CHALLENGE_CALL);;
