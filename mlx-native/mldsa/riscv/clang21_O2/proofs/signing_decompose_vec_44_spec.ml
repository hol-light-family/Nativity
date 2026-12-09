(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_88_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_vec.ml";;

let MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_decompose_vec "sign_decompose_pack_w1_44"
    (layout "mldsa44_polyveck_decompose_pack_w1")
    [0x9190;0x91a0;0x91b0;0x91c0;0x91d4;0x91e4;0x91f4;0x9218]
      (layout "mldsa44_poly_decompose") (layout "mldsa_polyw1_pack_88") 4 192 16
    [`S0`;`S1`;`S2`]
    MLDSA_NATIVE_POLY_DECOMPOSE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYW1_PACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    `mld_poly_decompose_lo_88` `mld_poly_decompose_hi_88` `mld_polyw1_pack_88`);;
