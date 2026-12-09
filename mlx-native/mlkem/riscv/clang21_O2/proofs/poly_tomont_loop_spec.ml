(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/poly_tomont.ml";;
needs "mlkem/riscv/lib/poly_tomont.ml";;

let RV32_TOMONT_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
  rv32im_mlkem_multilevel_O2_mlkem_poly_tomont_mc (layout_range "mlkem_poly_tomont");;

let RV32_TOMONT_LOOP_STMT = rv32_tomont_loop_stmt `rv32im_mlkem_multilevel_O2_load1`;;
let RV32_TOMONT_LOOP = assuming_proofs (fun () -> RV32_TOMONT_LOOP_RULE RV32_TOMONT_EXEC RV32_TOMONT_LOOP_STMT);;
