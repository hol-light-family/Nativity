(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_product_result_spec.ml";;

let RV32_INDCPA_ENC_RESULT = map2 rv32_indcpa_enc_product_result_rule [2;3;4]
  [RV32_KPKE_ENCRYPT_K2_RESULT;RV32_KPKE_ENCRYPT_K3_RESULT;RV32_KPKE_ENCRYPT_K4_RESULT];;
