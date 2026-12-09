(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_initial_loop_spec.ml";;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_0  =
  mldsa_rv32_uniform_initial_loop 0x7490
  `S1` `A7` `S9` `S10` `S3` MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_0;;

let MLDSA_UNIFORM_SCALAR_INITIAL_BUFFER  =
  mldsa_rv32_uniform_initial_loop 0x7288
  `S5` `S3` `S2` `S4` `S1` MLDSA_POLY_UNIFORM_INITIAL_CANDIDATE;;
