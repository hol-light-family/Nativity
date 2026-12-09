(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_pass_spec.ml";;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_1  =
  mldsa_rv32_uniform_pass false 0x7504 0x7548 840
  [`A1`,-864] `A0` `A2` `A3` `A4` `S11` `T1` [`A5`;`A6`;`A7`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_1;;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_2  =
  mldsa_rv32_uniform_pass false 0x7564 0x75a8 840
  [`A1`,-1728] `A0` `A2` `A3` `A4` `S6` `T0` [`A5`;`A6`;`A7`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_2;;

let MLDSA_UNIFORM_4X_INITIAL_BUFFER_3  =
  mldsa_rv32_uniform_pass false 0x75cc 0x7618 840
  [`A6`,0;`A1`,1;`A0`,2] `A2` `A3` `A4` `A5` `S7` `T2` [`A7`;`T0`;`T1`] MLDSA_POLY_UNIFORM_4X_INITIAL_CANDIDATE_3;;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_0  =
  mldsa_rv32_uniform_pass true 0x76a4 0x7700 168
  [`T2`,0;`T3`,1;`S9`,2] `A0` `S2` `S3` `S5` `S10` `A4` [`A1`;`A2`;`A3`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_0;;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_1  =
  mldsa_rv32_uniform_pass false 0x7710 0x7754 168
  [`A1`,-864] `A0` `S2` `S3` `S5` `S11` `A6` [`A2`;`A3`;`A4`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_1;;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_2  =
  mldsa_rv32_uniform_pass false 0x7764 0x77a8 168
  [`A1`,-1728] `A0` `S2` `S3` `S5` `S6` `A5` [`A2`;`A3`;`A4`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_2;;

let MLDSA_UNIFORM_4X_REFILL_BUFFER_3  =
  mldsa_rv32_uniform_pass false 0x77c4 0x7810 168
  [`A1`,0;`A2`,1;`A3`,2] `A0` `S2` `S3` `S5` `S7` `A7` [`A4`;`A5`;`A6`] MLDSA_POLY_UNIFORM_4X_REFILL_CANDIDATE_3;;

let MLDSA_UNIFORM_SCALAR_REFILL_BUFFER  =
  mldsa_rv32_uniform_pass true 0x730c 0x72f0 168
  [`S6`,0;`S3`,1;`S2`,2] `A0` `S7` `S8` `S9` `S4` `S1` [`A1`;`A2`;`A3`] MLDSA_POLY_UNIFORM_REFILL_CANDIDATE;;
