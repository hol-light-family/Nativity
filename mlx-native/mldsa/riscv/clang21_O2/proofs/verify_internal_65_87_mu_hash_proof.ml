(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_mu_hash_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_HASH_MU  =
  mldsa_verify_internal_hash_mu "verify_internal_65_mu_hash"
    0xf65c 0xf6b0 0x8020 0x98a0 576 (layout "mld_H65") 14 0xf694
    MLDSA_NATIVE_H65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_VERIFY_INTERNAL_87_HASH_MU  =
  mldsa_verify_internal_hash_mu "verify_internal_87_mu_hash"
    0x13f6c 0x13fbc 0x108e0 0x108a0 560 (layout "mld_H87") 13 0x13fa0
    MLDSA_NATIVE_H87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
