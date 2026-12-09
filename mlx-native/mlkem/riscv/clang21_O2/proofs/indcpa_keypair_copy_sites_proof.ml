(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_copy_sites_spec.ml";;

let RV32_KEYPAIR_CORE_COPY_SITES_K2 =
  RV32_KEYPAIR_COPY_SITE_RULE 2 0x8af8 RV32_KEYPAIR_CORE_RHO_K2;;

let RV32_KEYPAIR_CORE_COPY_SITES_K3 =
  RV32_KEYPAIR_COPY_SITE_RULE 3 0xbeec RV32_KEYPAIR_CORE_RHO_K3;;

let RV32_KEYPAIR_CORE_COPY_SITES_K4 =
  RV32_KEYPAIR_COPY_SITE_RULE 4 0x35dc RV32_KEYPAIR_CORE_RHO_K4;;
