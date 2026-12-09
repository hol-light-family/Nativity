(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_compare_spec.ml";;

let ENC_DERAND_K2_COMPARE = ENC_DERAND_COMPARE_RULE ENC_DERAND_K2_EXEC 0x97e8;;

let ENC_DERAND_K3_COMPARE = ENC_DERAND_COMPARE_RULE ENC_DERAND_K3_EXEC 0xcb30;;

let ENC_DERAND_K4_COMPARE = ENC_DERAND_COMPARE_RULE ENC_DERAND_K4_EXEC 0x4524;;
