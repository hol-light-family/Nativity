(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_exec.ml";;

needs "mldsa/riscv/clang21_O2/libmldsa.ml";;

needs "mldsa/riscv/clang21_O2/verify_internal_44.ml";;

let MLDSA_VERIFY_INTERNAL_44_EXEC =
  let entry = rv32im_mldsa_multilevel_O2_mldsa44_verify_internal_offset in
  RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa44_verify_internal_mc
    (entry,entry+rv32im_mldsa_multilevel_O2_mldsa44_verify_internal_size);;
