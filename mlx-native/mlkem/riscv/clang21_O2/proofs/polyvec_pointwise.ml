(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/polyvec_transform.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

needs "mlkem/riscv/lib/polyvec_pointwise.ml";;

let RV32_POLYVEC_POINTWISE_TAC opname k full sites =
  let symbol = "mlkem" ^ string_of_int(256*k) ^ "_polyvec_" ^ opname in
  RV32_POLYVEC_POINTWISE_UNROLLED_TAC `rv32im_mlkem_multilevel_O2_load1`
    MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
    opname k (MLKEM_RANDOM_WRAPPER_EXEC symbol) full sites;;
