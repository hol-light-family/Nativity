(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_core_rho_spec.ml";;

let RV32_KEYPAIR_JUMP_INBOUNDS = prove
 (RV32_KEYPAIR_JUMP_INBOUNDS_STMT,
  REWRITE_TAC[memaccess_inbounds_def;ALL]);;

let RV32_KEYPAIR_CORE_RHO_K2 = RV32_KEYPAIR_CORE_RHO_K2_PROOF ();;

let RV32_KEYPAIR_CORE_RHO_K3 = RV32_KEYPAIR_CORE_RHO_K3_PROOF ();;

let RV32_KEYPAIR_CORE_RHO_K4 = RV32_KEYPAIR_CORE_RHO_K4_PROOF ();;
