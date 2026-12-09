(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_t0_shared_spec.ml";;

let MLDSA_NATIVE_POLYETA_UNPACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_clang21_O2_full mldsa_polyeta_unpack_2_slice
    rv32_mldsa_polyeta_unpack_2_mc (layout "mldsa44_polyeta_unpack"));;

let MLDSA_NATIVE_POLYT0_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_image_full mldsa_polyt0_unpack_shared_slice
    mldsa_polyt0_unpack_shared_mc rv32im_mldsa_multilevel_O2_image
    rv32im_mldsa_multilevel_O2_load1 (layout "load1") (layout "mldsa_polyt0_unpack")
      (layout "libmldsa_size"));;
