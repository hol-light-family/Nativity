(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/poly_invntt_tomont.ml";;
needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/lib/invntt_layout.ml";;

let RV32_MLKEM_INVNTT_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1
  (layout "load1") rv32im_mlkem_multilevel_O2_mlkem_poly_invntt_tomont_mc
  (layout_range "mlkem_poly_invntt_tomont");;
