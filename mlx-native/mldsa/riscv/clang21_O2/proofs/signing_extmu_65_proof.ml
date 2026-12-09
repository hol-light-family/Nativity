(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_65_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  MLDSA_EXTMU_FULL_TAC MLDSA_SIGN65_EXTMU_EXEC (layout "mldsa65_signature_extmu")
    (layout "mldsa65_signature_internal") rv32_mldsa65_sign_extmu_core);;
