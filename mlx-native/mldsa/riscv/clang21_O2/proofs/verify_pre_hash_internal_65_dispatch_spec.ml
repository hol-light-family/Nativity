(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_65_return_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/prepare_domain_separation_prefix_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_dispatch_spec.ml";;

let MLDSA_VERIFY_PREHASH65_DISPATCH_STMT =
  mldsa_verify_prehash_dispatch_stmt
    rv32im_mldsa_multilevel_O2_mldsa65_verify_pre_hash_internal_offset
    (layout "mldsa65_verify_internal") 3309 1952
    (layout "mldsa65_prepare_domain_separation_prefix_jump_table")
    (layout "data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix")
    (layout "rodata_mld_get_hash_oid65_oid_map");;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_DISPATCH  = assuming_proofs (fun () ->
  mldsa_verify_prehash_dispatch MLDSA_VERIFY_PREHASH65_EXEC MLDSA_VERIFY_PREHASH65_DISPATCH_STMT
    rv32im_mldsa_multilevel_O2_mldsa65_verify_pre_hash_internal_offset
    (layout "mldsa65_prepare_domain_separation_prefix") (layout "mldsa65_verify_internal")
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;
