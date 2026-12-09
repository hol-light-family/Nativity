(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk_compare_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/lib/check_pk.ml";;

let CHECKPK_BODY_TAC = CHECKPK_SEGMENT_BODY_TAC
  `rv32im_mlkem_multilevel_O2_load1` MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET
  MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;

let CHECKPK_CORRECT_TAC = CHECKPK_CORRECT_WITH_TAC CHECKPK_BODY_TAC
  MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT;;

let CHECKPK_FULL_TAC = CHECKPK_FULL_WITH_TAC CHECKPK_BODY_TAC
  MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE;;
