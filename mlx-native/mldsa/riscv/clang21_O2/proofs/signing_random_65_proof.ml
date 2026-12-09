(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_random_65_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  mldsa_random_sign_tac MLDSA_SIGN65_EXEC (layout "mldsa65_signature")
    (layout "mldsa65_signature_internal") 65 rv32_mldsa65_core_full);;
