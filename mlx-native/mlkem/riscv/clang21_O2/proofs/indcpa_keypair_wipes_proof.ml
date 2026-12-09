(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_wipes_spec.ml";;

let RV32_INDCPA_KEYPAIR_WIPES_K2 = RV32_INDCPA_KEYPAIR_WIPES_RULE 2;;

let RV32_INDCPA_KEYPAIR_WIPES_K3 = RV32_INDCPA_KEYPAIR_WIPES_RULE 3;;

let RV32_INDCPA_KEYPAIR_WIPES_K4 = RV32_INDCPA_KEYPAIR_WIPES_RULE 4;;
