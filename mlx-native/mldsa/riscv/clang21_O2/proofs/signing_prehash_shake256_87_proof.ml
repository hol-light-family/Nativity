(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR = prove
 (MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
  mldsa_sign_shake256_tac MLDSA_SIGN87_XOF_EXEC (layout "mldsa87_signature_pre_hash_shake256")
    (layout "mldsa87_signature_internal") (layout "rodata_mld_get_hash_oid87_oid_map_shake256") 87 rv32_mldsa87_core_full
    MLDSA_SIGN87_XOF_OID);;
