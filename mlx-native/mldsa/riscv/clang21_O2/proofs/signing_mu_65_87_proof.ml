(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mu_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MU_CALL  =
  mldsa_signing_mu_call "sign_mu_select_65" 0xe864 (layout "mld_H65") false;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MU_CALL  =
  mldsa_signing_mu_call "sign_mu_select_87" 0x131ac (layout "mld_H87") true;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MU  =
  mldsa_signing_mu "sign_mu_65" 0xe864 0xe8a8 576 `S3`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MU_CALL MLDSA_NATIVE_H65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MU  =
  mldsa_signing_mu "sign_mu_87" 0x131ac 0x131e4 560 `S2`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MU_CALL MLDSA_NATIVE_H87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
