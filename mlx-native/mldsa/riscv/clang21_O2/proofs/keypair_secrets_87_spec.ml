(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_secrets.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_eta_4x_87_spec.ml";;

let MLDSA87_KEYPAIR_SAMPLE_AND_PACK_SECRETS  = assuming_proofs (fun () ->
  mldsa_keypair_sample_pack 8 7 2 96 `mld_polyeta_pack_2` 2272
    MLDSA_NATIVE_POLY_UNIFORM_ETA_4X_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
      (layout "mldsa87_poly_uniform_eta_4x")
    [0x12b54,0x12bac,0x12bf0,[11;12;13;14],[32;1056;2080;3104],MLDSA87_KEYPAIR_PACK_ETA_GROUP_1;
     0x12bf0,0x12c1c,0x12c60,[7;8;9;10],[32;1056;2080;3104],MLDSA87_KEYPAIR_PACK_ETA_GROUP_2;
     0x12c60,0x12cac,0x12ce0,[4;5;6;255],[4128;5152;6176;32],MLDSA87_KEYPAIR_PACK_ETA_GROUP_3;
     0x12ce0,0x12d08,0x12d4c,[0;1;2;3],[32;1056;2080;3104],MLDSA87_KEYPAIR_PACK_ETA_GROUP_4]);;
