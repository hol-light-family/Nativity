(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/shake128_squeezeblocks_rule_spec.ml";;

let RV32_SHAKE128_SQUEEZE_1_FULL = rv32_shake128_squeezeblocks_rule 1;;

let RV32_SHAKE128_SQUEEZE_3_FULL = rv32_shake128_squeezeblocks_rule 3;;
