(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_ntt_rho.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_65_spec.ml";;

let MLDSA65_KEYPAIR_NTT_RHO  = assuming_proofs (fun () ->
  mldsa_keypair_ntt_rho 65 5 0xe40c (layout "mldsa65_polyvecl_ntt") 0xe430 0xe454
    (layout "mld_compute_pack_t0_t165") 768 1536
  MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
