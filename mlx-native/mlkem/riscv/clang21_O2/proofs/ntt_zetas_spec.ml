(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/ntt_zetas.ml";;

let RV32_MLK_ZETAS_IMAGE = assuming_proofs (fun () -> RV32_MLK_ZETAS_IMAGE_RULE
  rv32im_mlkem_multilevel_O2_load0 rv32im_mlkem_multilevel_O2_image);;
