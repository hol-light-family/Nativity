(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_copy_spec.ml";;

let ENC_DERAND_K2_COPY = ENC_DERAND_COPY_RULE ENC_DERAND_K2_EXEC 0x9854 800;;

let ENC_DERAND_K3_COPY = ENC_DERAND_COPY_RULE ENC_DERAND_K3_EXEC 0xcb9c 1184;;

let ENC_DERAND_K4_COPY = ENC_DERAND_COPY_RULE ENC_DERAND_K4_EXEC 0x4594 1568;;
