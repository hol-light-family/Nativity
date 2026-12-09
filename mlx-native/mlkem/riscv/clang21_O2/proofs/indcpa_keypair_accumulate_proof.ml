(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_accumulate_spec.ml";;

let RV32_KEYPAIR_ACCUMULATE_K2 = RV32_KEYPAIR_ACCUMULATE_K2_PROOF ();;

let RV32_KEYPAIR_ACCUMULATE_K3 = RV32_KEYPAIR_ACCUMULATE_K3_PROOF ();;

let RV32_KEYPAIR_ACCUMULATE_K4 = RV32_KEYPAIR_ACCUMULATE_K4_PROOF ();;
