(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/polyvec_compress.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_transform.ml";;

let RV32_POLYVEC_COMPRESS_TAC full exec wrapper sites =
  let k = length sites in
  let bits = if k=4 then 11 else 10 and depth = if k=4 then 32 else 0 in
  let callee = "mlkem_poly_compress_d" ^ string_of_int bits and packed = bits*32 in
  let trace = rv32_polyvec_trace ~frame:depth full wrapper callee sites
    [`a:int32`,512; `r:int32`,packed] [4;8;12] in
  MLKEM_VEC2_BYTES_INIT_TAC ~frame:(depth+16) full trace `x:num->int16` THEN
  RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_POLYVEC_COMPRESS_COMPOSE_TAC bits k depth (RV32_POLYVEC_IMAGE_CALLS_TAC exec callee sites);;
