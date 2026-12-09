(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_loop_spec.ml";;

let RV32_REJ_LOOPS = map2 (fun l (step,bounds) -> rv32_rej_loop_rule l step bounds)
  rv32_rej_loops (zip RV32_REJ_STEPS RV32_REJ_BOUNDS);;
