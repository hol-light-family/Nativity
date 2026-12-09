(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_common_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  mldsa_random_sign_statement 87
    (layout "mldsa87_signature") rv32_mldsa87_core_full;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_SIGN87_EXEC = MLDSA_SIGNING_EXEC "mldsa87_signature" (layout_range "mldsa87_signature");;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = assume_spec MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
