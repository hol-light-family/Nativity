(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_k2_spec.ml";;

let RV32_INDCPA_KEYPAIR_BODY_K2 = RV32_INDCPA_KEYPAIR_BODY_K2_RULE
  MLKEM512_INDCPA_KEYPAIR_HASH_FULL RV32_INDCPA_MATRIX_K2_FULL RV32_INDCPA_NOISE_K2_FULL
  RV32_INDCPA_KEYPAIR_CORE_K2 RV32_INDCPA_KEYPAIR_WIPES_K2;;
