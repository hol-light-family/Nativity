(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_pack_spec.ml";;

let RV32_INDCPA_ENC_PACK_K2 = RV32_INDCPA_ENC_PACK_K2_PROOF ();;

let RV32_INDCPA_ENC_PACK_K3 = RV32_INDCPA_ENC_PACK_K3_PROOF ();;

let RV32_INDCPA_ENC_PACK_K4 = RV32_INDCPA_ENC_PACK_K4_PROOF ();;
