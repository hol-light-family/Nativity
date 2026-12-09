(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_rng_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  =
  mldsa_sign44_native_public MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL_STMT
    (prove(mldsa_extmu_rng_stmt 2420 (mldsa_sign44_native_wrapper_template
        MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT),
      MLDSA_EXTMU_FULL_TAC MLDSA_SIGNING_EXTMU_EXEC (layout "mldsa44_signature_extmu")
        (layout "mldsa44_signature_internal") rv32_mldsa44_native_extmu_core));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  =
  mldsa_extmu_rng_result MLDSA_SIGN65_EXTMU_EXEC (layout "mldsa65_signature_extmu")
    (layout "mldsa65_signature_internal") 3309
    rv32_mldsa65_sign_extmu_core MLDSA_SIGN65_EXTMU_CORE
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_STAGES
    MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  =
  mldsa_extmu_rng_result MLDSA_SIGN87_EXTMU_EXEC (layout "mldsa87_signature_extmu")
    (layout "mldsa87_signature_internal") 4627
    rv32_mldsa87_sign_extmu_core MLDSA_SIGN87_EXTMU_CORE
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_STAGES
    MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
