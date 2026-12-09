(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pack_sk_rho_key_tr_spec.ml";;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  MLDSA_RV32_PACK_SK_RULE 44 (layout "mldsa44_pack_sk_rho_key_tr");;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  MLDSA_RV32_PACK_SK_RULE 65 (layout "mldsa65_pack_sk_rho_key_tr");;

let MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  MLDSA_RV32_PACK_SK_RULE 87 (layout "mldsa87_pack_sk_rho_key_tr");;
