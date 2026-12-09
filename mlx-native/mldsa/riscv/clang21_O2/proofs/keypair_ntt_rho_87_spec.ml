(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_ntt_rho.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_87_spec.ml";;

let MLDSA87_KEYPAIR_NTT_RHO  = assuming_proofs (fun () ->
  mldsa_keypair_ntt_rho 87 7 0x12d4c (layout "mldsa87_polyvecl_ntt") 0x12d74 0x12d98
    (layout "mld_compute_pack_t0_t187") 800 1568
  MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
