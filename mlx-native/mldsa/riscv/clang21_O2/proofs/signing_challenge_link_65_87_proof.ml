(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_link_65_87_spec.ml";;

let MLDSA_SIGNING_65_IMAGE_CHALLENGES  =
  mldsa_signing_wide_image_challenges (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820 49 48
    MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_SIGNING_87_IMAGE_CHALLENGES  =
  mldsa_signing_wide_image_challenges (layout "mldsa87_poly_challenge") 0x1348c 0x14120
    0x1a120 60 64
    MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
