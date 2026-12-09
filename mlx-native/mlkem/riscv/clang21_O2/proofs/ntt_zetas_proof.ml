(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/ntt_zetas_spec.ml";;

let RV32_MLK_ZETAS_IMAGE = RV32_MLK_ZETAS_IMAGE_RULE
  rv32im_mlkem_multilevel_O2_load0 rv32im_mlkem_multilevel_O2_image;;
