(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_copy_rho.ml";;

let MLDSA44_PK_FROM_SK_COPY_RHO  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_copy_rho 0xbe28 0xbe40 0xbe6c (layout "mld_compute_pack_t0_t144") 0xaa0 0x1b40);;
