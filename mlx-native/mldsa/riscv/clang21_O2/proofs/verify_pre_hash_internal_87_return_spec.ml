(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_return.ml";;

needs "mldsa/riscv/clang21_O2/verify_pre_hash_internal_87.ml";;

let MLDSA_VERIFY_PREHASH87_EXEC =
  mldsa_verify_prehash_exec
    rv32im_mldsa_multilevel_O2_mldsa87_verify_pre_hash_internal_offset
    rv32im_mldsa_multilevel_O2_mldsa87_verify_pre_hash_internal_size
    rv32im_mldsa_multilevel_O2_mldsa87_verify_pre_hash_internal_mc;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_prehash_return MLDSA_VERIFY_PREHASH87_EXEC
    rv32im_mldsa_multilevel_O2_mldsa87_verify_pre_hash_internal_offset);;
