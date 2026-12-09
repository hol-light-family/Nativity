(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_return_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_RETURN  =
  mldsa_verify_prehash_return MLDSA_VERIFY_PREHASH44_EXEC
    rv32im_mldsa_multilevel_O2_mldsa44_verify_pre_hash_internal_offset;;
