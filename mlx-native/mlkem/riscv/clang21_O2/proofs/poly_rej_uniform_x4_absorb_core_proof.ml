(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_x4_absorb_core_spec.ml";;

let rv32_rej_x4_absorb_short_core_rule =
  rv32_keccak_x4_absorb_short_rule `rv32im_mlkem_multilevel_O2_load1` RV32_REJ_ABSORB4_CORE_EXEC
    RV32_REJ_X4_XOR;;
