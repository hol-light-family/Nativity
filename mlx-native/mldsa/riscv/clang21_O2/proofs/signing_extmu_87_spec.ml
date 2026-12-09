(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_common.ml";;

let rv32_mldsa87_sign_extmu_core =
  mldsa_signing_extmu_core 87 (layout "mldsa87_signature_internal") "rv32_mldsa87_sign_extmu_core";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  mldsa_signing_extmu_statement 87
    (layout "mldsa87_signature_extmu") rv32_mldsa87_sign_extmu_core;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_SIGN87_EXTMU_EXEC =
  MLDSA_SIGNING_EXEC "mldsa87_signature_extmu" (layout_range "mldsa87_signature_extmu");;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = assume_spec MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
