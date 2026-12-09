(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_common.ml";;

let rv32_mldsa44_sign_extmu_core =
  mldsa_signing_extmu_core 44 (layout "mldsa44_signature_internal") "rv32_mldsa44_sign_extmu_core";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  mldsa_signing_extmu_statement 44
    (layout "mldsa44_signature_extmu") rv32_mldsa44_sign_extmu_core;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_SIGNING_EXTMU_EXEC =
  MLDSA_SIGNING_EXEC "mldsa44_signature_extmu" (layout_range "mldsa44_signature_extmu");;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
