(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_chknorm.ml";;

needs "mldsa/riscv/clang21_O2/polyvecl_chknorm_87.ml";;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_chknorm_mc
    (rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_chknorm_offset,
     rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_chknorm_offset + rv32im_mldsa_multilevel_O2_mldsa87_polyvecl_chknorm_size);;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 mldsa_polyvecl_chknorm_full_stmt 7 32 (layout "mldsa87_polyvecl_chknorm");;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 mldsa_polyvecl_chknorm_correct_stmt 7 32 (layout "mldsa87_polyvecl_chknorm");;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 mldsa_polyvecl_chknorm_safe_stmt 7 32 (layout "mldsa87_polyvecl_chknorm");;

let MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLYVECL_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
