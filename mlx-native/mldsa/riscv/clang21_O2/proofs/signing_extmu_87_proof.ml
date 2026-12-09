(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  MLDSA_EXTMU_FULL_TAC MLDSA_SIGN87_EXTMU_EXEC (layout "mldsa87_signature_extmu")
    (layout "mldsa87_signature_internal") rv32_mldsa87_sign_extmu_core);;
