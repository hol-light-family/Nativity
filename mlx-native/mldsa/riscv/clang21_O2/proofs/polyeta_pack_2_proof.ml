(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_2_spec.ml";;

let MLDSA44_POLYETA_PACK_SEGMENT_FULL  =
  mldsa_polyeta_pack2 rv32im_mldsa_multilevel_O2_load1
    0x4440 44 (layout "mldsa44_polyeta_pack");;

let MLDSA87_POLYETA_PACK_SEGMENT_FULL  =
  mldsa_polyeta_pack2 rv32im_mldsa_multilevel_O2_load1
    0x4440 87 (layout "mldsa87_polyeta_pack");;

let MLDSA_NATIVE_POLYETA_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_pack_image_full MLDSA44_POLYETA_PACK_SEGMENT_FULL
    (SPECL [`n:num`;`mldsa44_polyeta_pack:num`] MLDSA_RV32_ETA2_BOUNDS) 32 96 32;;

let MLDSA_NATIVE_POLYETA_PACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_pack_image_full MLDSA87_POLYETA_PACK_SEGMENT_FULL
    (SPECL [`n:num`;`mldsa87_polyeta_pack:num`] MLDSA_RV32_ETA2_BOUNDS) 32 96 32;;
