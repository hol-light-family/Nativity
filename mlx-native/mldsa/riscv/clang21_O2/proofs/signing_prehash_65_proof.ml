(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_65_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  mldsa_sign_prehash_tac MLDSA_SIGN65_PH_EXEC (layout "mldsa65_signature_pre_hash_internal")
    (layout "mldsa65_signature_internal")
    (layout "mldsa65_prepare_domain_separation_prefix") 65 rv32_mldsa65_core_full
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;
