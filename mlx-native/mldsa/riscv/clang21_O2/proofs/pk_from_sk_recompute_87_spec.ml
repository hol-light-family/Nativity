(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_recompute.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decode_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_copy_rho_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_87_spec.ml";;

let MLDSA87_PK_FROM_SK_RECOMPUTE  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_recompute 8 7 96 2 `mld_polyeta_unpack_2` 64544 0x14abc 0x14b70
  MLDSA87_PK_FROM_SK_DECODE_AND_NTT MLDSA87_PK_FROM_SK_COPY_RHO MLDSA_NATIVE_COMPUTE_PACK_T0_T1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
