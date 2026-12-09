(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_secrets.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_eta_4x_65_spec.ml";;

let MLDSA65_KEYPAIR_SAMPLE_AND_PACK_SECRETS  = assuming_proofs (fun () ->
  mldsa_keypair_sample_pack 6 5 4 128 `mld_polyeta_pack_4` 2784
    MLDSA_NATIVE_POLY_UNIFORM_ETA_4X_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
      (layout "mldsa65_poly_uniform_eta_4x")
    [0xe298,0xe2ec,0xe330,[7;8;9;10],[32;1056;2080;3104],MLDSA65_KEYPAIR_PACK_ETA_GROUP_1;
     0xe330,0xe368,0xe39c,[4;5;6;255],[4128;32;1056;2080],MLDSA65_KEYPAIR_PACK_ETA_GROUP_2;
     0xe39c,0xe3c8,0xe40c,[0;1;2;3],[32;1056;2080;3104],MLDSA65_KEYPAIR_PACK_ETA_GROUP_3]);;
