(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_random_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  mldsa_random_sign_tac MLDSA_SIGN87_EXEC (layout "mldsa87_signature")
    (layout "mldsa87_signature_internal") 87 rv32_mldsa87_core_full);;
