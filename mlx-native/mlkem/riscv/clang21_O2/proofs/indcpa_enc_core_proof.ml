(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_core_spec.ml";;

let RV32_INDCPA_ENC_CORE = map rv32_indcpa_enc_core_rule [2;3;4];;
