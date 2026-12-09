(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sampler_x4_initial_spec.ml";;

let MLDSA_UNIFORM_4X_INITIAL_SHAKE  =
  mldsa_rv32_sampler_initial true 0x742c 0x7448 0x7470 5;;

let MLDSA44_ETA_4X_INITIAL_SHAKE  =
  mldsa_rv32_sampler_initial false 0x8060 0x807c 0x80a0 1;;

let MLDSA65_ETA_4X_INITIAL_SHAKE  =
  mldsa_rv32_sampler_initial false 0xc72c 0xc748 0xc770 2;;

let MLDSA87_ETA_4X_INITIAL_SHAKE  =
  mldsa_rv32_sampler_initial false 0x10b6c 0x10b88 0x10bac 1;;
