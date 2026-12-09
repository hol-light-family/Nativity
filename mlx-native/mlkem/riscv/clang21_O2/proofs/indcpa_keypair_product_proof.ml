(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_product_spec.ml";;

let RV32_KEYPAIR_PRODUCT_K2 = RV32_KEYPAIR_PRODUCT_RULE 2 BASEMUL2_ROW_EVEN BASEMUL2_ROW_ODD;;

let RV32_KEYPAIR_PRODUCT_K3 = RV32_KEYPAIR_PRODUCT_RULE 3 BASEMUL3_ROW_EVEN BASEMUL3_ROW_ODD;;

let RV32_KEYPAIR_PRODUCT_K4 = RV32_KEYPAIR_PRODUCT_RULE 4 BASEMUL4_ROW_EVEN BASEMUL4_ROW_ODD;;
