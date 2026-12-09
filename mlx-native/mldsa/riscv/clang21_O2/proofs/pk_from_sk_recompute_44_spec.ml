(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_recompute.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_copy_rho_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_44_spec.ml";;

let MLDSA44_PK_FROM_SK_RECOMPUTE  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_recompute 4 4 96 2 `mld_polyeta_unpack_2` 23616 0xbdd0 0xbe70
  MLDSA44_PK_FROM_SK_DECODE_AND_NTT MLDSA44_PK_FROM_SK_COPY_RHO MLDSA_NATIVE_COMPUTE_PACK_T0_T1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
