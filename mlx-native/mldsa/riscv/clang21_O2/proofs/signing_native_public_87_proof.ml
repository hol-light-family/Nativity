(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_public_87_spec.ml";;

let MLDSA_SIGN87_NATIVE_EXTMU_CORE  =
  mldsa_extmu_core_specialization rv32_mldsa87_native_core_full rv32_mldsa87_native_extmu_core;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign87_native_public
    (prove(mldsa_sign87_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_random_sign_tac ~observation:mldsa_sign87_native_model ~result:MLDSA_SIGN87_NATIVE_PURE_MU
         ~sign:rv32_mldsa_native_pure MLDSA_SIGN87_EXEC (layout "mldsa87_signature")
           (layout "mldsa87_signature_internal") 87 rv32_mldsa87_native_core_full));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign87_native_public
    (mldsa_extmu_full_from_core
      (prove(mldsa_sign87_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      MLDSA_EXTMU_FULL_TAC MLDSA_SIGN87_EXTMU_EXEC (layout "mldsa87_signature_extmu")
        (layout "mldsa87_signature_internal") rv32_mldsa87_native_extmu_core)) MLDSA_SIGN87_NATIVE_EXTMU_CORE);;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign87_native_public
    (prove(mldsa_sign87_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_prehash_tac ~observation:mldsa_sign87_native_model ~result:MLDSA_SIGN87_NATIVE_PH_RESULT
         MLDSA_SIGN87_PH_EXEC (layout "mldsa87_signature_pre_hash_internal")
           (layout "mldsa87_signature_internal") (layout "mldsa87_prepare_domain_separation_prefix") 87 rv32_mldsa87_native_core_full
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  =
  mldsa_sign87_native_public
    (prove(mldsa_sign87_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_shake256_tac ~observation:mldsa_sign87_native_model ~result:MLDSA_SIGN87_NATIVE_XOF_RESULT
         MLDSA_SIGN87_XOF_EXEC (layout "mldsa87_signature_pre_hash_shake256")
           (layout "mldsa87_signature_internal") (layout "rodata_mld_get_hash_oid87_oid_map_shake256") 87 rv32_mldsa87_native_core_full
    MLDSA_SIGN87_XOF_OID));;

