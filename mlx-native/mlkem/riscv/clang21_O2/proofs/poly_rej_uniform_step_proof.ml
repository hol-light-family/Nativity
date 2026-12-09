(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_step_spec.ml";;

let RV32_REJ_STEPS = map2 (fun l (p,q) -> rv32_rej_regular_step l p q)
  rv32_rej_loops (zip RV32_REJ_PAIR_STEPS RV32_REJ_LOOP_TAILS);;

let RV32_REJ_BOUNDS = map2 (fun l (_,d) -> RV32_REJ_EVENTS_INBOUNDS l d) rv32_rej_loops RV32_REJ_STEPS;;
