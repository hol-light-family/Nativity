(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/polyt1_pack_slice.ml";;

needs "mldsa/riscv/clang21_O2/libmldsa.ml";;

let MLDSA_NATIVE_POLYT1_PACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_polyt_pack_image_full MLDSA_POLYT1_PACK_SLICE_FULL rv32_mldsa_polyt1_pack_mc
    rv32im_mldsa_multilevel_O2_image
    rv32im_mldsa_multilevel_O2_load1 (layout "load1") (layout "mldsa_polyt1_pack")
      (layout "libmldsa_size"));;
