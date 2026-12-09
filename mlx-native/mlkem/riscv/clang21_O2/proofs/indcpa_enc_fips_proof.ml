(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_fips_spec.ml";;

let RV32_KPKE_ENCRYPT_K2_RESULT = prove
 (RV32_KPKE_ENCRYPT_K2_RESULT_STMT,RV32_KPKE_ENCRYPT_RESULT_TAC 2);;

let RV32_KPKE_ENCRYPT_K3_RESULT = prove
 (RV32_KPKE_ENCRYPT_K3_RESULT_STMT,RV32_KPKE_ENCRYPT_RESULT_TAC 3);;

let RV32_KPKE_ENCRYPT_K4_RESULT = prove
 (RV32_KPKE_ENCRYPT_K4_RESULT_STMT,RV32_KPKE_ENCRYPT_RESULT_TAC 4);;
