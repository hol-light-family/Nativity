(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_tail_spec.ml";;

let rv32_rej_regular_step l =
  let exec = if l.header >= layout "mlkem_poly_rej_uniform" then
    RV32_REJ_SCALAR_EXEC else RV32_REJ_X4_EXEC in
  rv32_rej_regular_step_for exec l;;

let RV32_REJ_STEPS = assuming_proofs (fun () -> map2 (fun l (p,q) -> rv32_rej_regular_step l p q)
  rv32_rej_loops (zip RV32_REJ_PAIR_STEPS RV32_REJ_LOOP_TAILS));;

let RV32_REJ_BOUNDS = assuming_proofs (fun () -> map2 (fun l (_,d) -> RV32_REJ_EVENTS_INBOUNDS l d) rv32_rej_loops RV32_REJ_STEPS);;
