(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_recompute.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_copy_rho_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_65_spec.ml";;

let MLDSA65_PK_FROM_SK_RECOMPUTE  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_recompute 6 5 128 4 `mld_polyeta_unpack_4` 37920 0x101b4 0x10258
  MLDSA65_PK_FROM_SK_DECODE_AND_NTT MLDSA65_PK_FROM_SK_COPY_RHO MLDSA_NATIVE_COMPUTE_PACK_T0_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
