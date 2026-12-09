(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_32_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_decompose_vec.ml";;

let MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_decompose_vec "sign_decompose_pack_w1_65"
    (layout "mldsa65_polyveck_decompose_pack_w1")
    [0xd98c;0xd99c;0xd9ac;0xd9bc;0xd9d0;0xd9e0;0xd9f0;0xda00;0xda14;0xda24;0xda3c;0xda64]
      (layout "mldsa65_poly_decompose") (layout "mldsa_polyw1_pack_32") 6 128 32
    [`S0`;`S1`;`S2`;`S3`]
    MLDSA_NATIVE_POLY_DECOMPOSE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYW1_PACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    `mld_poly_decompose_lo_32` `mld_poly_decompose_hi_32` `mld_polyw1_pack_32`);;

let MLDSA_NATIVE_POLYVECK_DECOMPOSE_PACK_W1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_decompose_vec "sign_decompose_pack_w1_87"
    (layout "mldsa87_polyveck_decompose_pack_w1")
    [0x1210c;0x1211c;0x1212c;0x1213c;0x12150;0x12160;0x12170;0x12180;0x12194;0x121a4;
      0x121bc;0x121cc;0x121e4;0x121f4;0x1220c;0x12234] (layout "mldsa87_poly_decompose")
      (layout "mldsa_polyw1_pack_32") 8 128 32
    [`S0`;`S1`;`S2`;`S3`]
    MLDSA_NATIVE_POLY_DECOMPOSE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_POLYW1_PACK_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    `mld_poly_decompose_lo_32` `mld_poly_decompose_hi_32` `mld_polyw1_pack_32`);;
