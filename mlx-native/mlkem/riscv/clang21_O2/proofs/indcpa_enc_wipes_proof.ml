(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_wipes_spec.ml";;

let RV32_INDCPA_ENC_WIPES_FULL = map (RV32_INDCPA_ENC_WIPES_RULE false) [2;3;4];;

let RV32_INDCPA_ENC_WIPES_CORRECT = map (RV32_INDCPA_ENC_WIPES_RULE true) [2;3;4];;
