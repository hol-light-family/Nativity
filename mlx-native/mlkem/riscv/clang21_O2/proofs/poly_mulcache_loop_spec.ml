(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_mulcache_pair_spec.ml";;

let rv32_mulcache_events = rv32_mulcache_event_rule "rv32_mulcache_events" `rv32im_mlkem_multilevel_O2_load1`;;

let RV32_MULCACHE_LOOP = assuming_proofs (fun () -> RV32_MULCACHE_LOOP_RULE `rv32im_mlkem_multilevel_O2_load1` RV32_MULCACHE_EXEC
  RV32_MULCACHE_PAIR rv32_mulcache_events);;
