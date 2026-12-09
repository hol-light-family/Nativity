(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_87_dispatch_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_DISPATCH  =
  mldsa_verify_prehash_dispatch MLDSA_VERIFY_PREHASH87_EXEC MLDSA_VERIFY_PREHASH87_DISPATCH_STMT
    rv32im_mldsa_multilevel_O2_mldsa87_verify_pre_hash_internal_offset
    (layout "mldsa87_prepare_domain_separation_prefix") (layout "mldsa87_verify_internal")
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT;;
