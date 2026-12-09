(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_hash_pack_spec.ml";;

let MLDSA44_KEYPAIR_HASH_PACK  =
  mldsa_rv32_keypair_hash_pack 44 0x9ad0 0x9b04 0x9b2c (layout "mldsa44_pack_sk_rho_key_tr")
    1312 0x1020 `S2`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA65_KEYPAIR_HASH_PACK  =
  mldsa_rv32_keypair_hash_pack 65 0xe458 0xe48c 0xe4b4 (layout "mldsa65_pack_sk_rho_key_tr")
    1952 0x1420 `S2`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA87_KEYPAIR_HASH_PACK  =
  mldsa_rv32_keypair_hash_pack 87 0x12d9c 0x12dd4 0x12dfc
    (layout "mldsa87_pack_sk_rho_key_tr") 2592 0x1c20 `S5`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
