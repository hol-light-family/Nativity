(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_step_spec.ml";;

let rv32_rej_loop_rule l =
  let exec = if l.header >= layout "mlkem_poly_rej_uniform" then
    RV32_REJ_SCALAR_EXEC else RV32_REJ_X4_EXEC in
  rv32_rej_loop_rule_for `rv32im_mlkem_multilevel_O2_load1` exec l;;

let RV32_REJ_LOOPS = assuming_proofs (fun () -> map2 (fun l (step,bounds) -> rv32_rej_loop_rule l step bounds)
  rv32_rej_loops (zip RV32_REJ_STEPS RV32_REJ_BOUNDS));;
