(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_pair_spec.ml";;

let rv32_rej_tail_parts = rv32_rej_tail_parts_for `rv32im_mlkem_multilevel_O2_load1`;;
let RV32_REJ_TAIL_RULE = assuming_proofs (fun () -> RV32_REJ_TAIL_RULE_FOR `rv32im_mlkem_multilevel_O2_load1`);;

let RV32_REJ_LOOP_TAILS = map (fun l ->
  RV32_REJ_TAIL_RULE l (if l.header >= layout "mlkem_poly_rej_uniform" then
                          RV32_REJ_SCALAR_EXEC else RV32_REJ_X4_EXEC)) rv32_rej_loops;;
