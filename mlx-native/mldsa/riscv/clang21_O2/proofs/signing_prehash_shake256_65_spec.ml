(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_common_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  mldsa_sign_shake_statement 65
    (layout "mldsa65_signature_pre_hash_shake256") rv32_mldsa65_core_full;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = assume_spec MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_SIGN65_XOF_EXEC = MLDSA_SIGNING_EXEC "mldsa65_signature_pre_hash_shake256"
  (layout_range "mldsa65_signature_pre_hash_shake256");;

let MLDSA_SIGN65_XOF_OID = List.nth (mldsa_prefix_oid_bytes (layout "rodata_mld_get_hash_oid65_oid_map")) 11;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = assume_spec MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
