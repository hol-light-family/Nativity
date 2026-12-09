(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_layer_spec.ml";;

let RV32_INVNTT_LAYERS = map (RV32_INVNTT_LAYER_RULE
  (lhs(concl rv32im_mlkem_multilevel_O2_load1)) RV32_MLKEM_INVNTT_EXEC RV32_INVNTT_BLOCK) (0--6);;
