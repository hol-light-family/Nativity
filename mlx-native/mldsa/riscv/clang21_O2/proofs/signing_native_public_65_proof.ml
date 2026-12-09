(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_public_65_spec.ml";;

let MLDSA_SIGN65_NATIVE_EXTMU_CORE  =
  mldsa_extmu_core_specialization rv32_mldsa65_native_core_full rv32_mldsa65_native_extmu_core;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_random_sign_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_PURE_MU
         ~sign:rv32_mldsa_native_pure MLDSA_SIGN65_EXEC (layout "mldsa65_signature")
           (layout "mldsa65_signature_internal") 65 rv32_mldsa65_native_core_full));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign65_native_public
    (mldsa_extmu_full_from_core
      (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      MLDSA_EXTMU_FULL_TAC MLDSA_SIGN65_EXTMU_EXEC (layout "mldsa65_signature_extmu")
        (layout "mldsa65_signature_internal") rv32_mldsa65_native_extmu_core)) MLDSA_SIGN65_NATIVE_EXTMU_CORE);;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_prehash_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_PH_RESULT
         MLDSA_SIGN65_PH_EXEC (layout "mldsa65_signature_pre_hash_internal")
           (layout "mldsa65_signature_internal") (layout "mldsa65_prepare_domain_separation_prefix") 65 rv32_mldsa65_native_core_full
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_shake256_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_XOF_RESULT
         MLDSA_SIGN65_XOF_EXEC (layout "mldsa65_signature_pre_hash_shake256")
           (layout "mldsa65_signature_internal") (layout "rodata_mld_get_hash_oid65_oid_map_shake256") 65 rv32_mldsa65_native_core_full
    MLDSA_SIGN65_XOF_OID));;

