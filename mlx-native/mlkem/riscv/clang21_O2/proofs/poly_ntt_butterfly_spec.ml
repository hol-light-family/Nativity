(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/poly_ntt.ml";;
needs "lib/riscv/image_exec.ml";;
needs "mlkem/riscv/lib/ntt_butterfly.ml";;

let RV32_MLKEM_NTT_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1
  (layout "load1") rv32im_mlkem_multilevel_O2_mlkem_poly_ntt_mc
  (layout_range "mlkem_poly_ntt");;

let RV32_NTT_BUTTERFLY_STMT = rv32_ntt_butterfly_stmt (lhs(concl rv32im_mlkem_multilevel_O2_load1));;
let RV32_NTT_BUTTERFLY = assuming_proofs (fun () -> RV32_NTT_BUTTERFLY_RULE RV32_MLKEM_NTT_EXEC RV32_NTT_BUTTERFLY_STMT);;
