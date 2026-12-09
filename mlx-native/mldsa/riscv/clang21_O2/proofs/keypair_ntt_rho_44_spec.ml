(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_ntt_rho.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_44_spec.ml";;

let MLDSA44_KEYPAIR_NTT_RHO  = assuming_proofs (fun () ->
  mldsa_keypair_ntt_rho 44 4 0x9a84 (layout "mldsa44_polyvecl_ntt") 0x9aa8 0x9acc
    (layout "mld_compute_pack_t0_t144") 512 896
  MLDSA_NATIVE_POLYVECL_NTT_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
