(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_block_spec.ml";;

let MLDSA_SHAKE256_ABSORB_FIRST_BLOCK  =
  mldsa_rv32_shake_absorb_block 136 (layout "mldsa_shake256_absorb") true;;

let MLDSA_SHAKE256_ABSORB_REPEAT_BLOCK  =
  mldsa_rv32_shake_absorb_block 136 (layout "mldsa_shake256_absorb") false;;

let MLDSA_SHAKE128_ABSORB_FIRST_BLOCK  =
  mldsa_rv32_shake_absorb_block 168 (layout "mldsa_shake128_absorb") true;;

let MLDSA_SHAKE128_ABSORB_REPEAT_BLOCK  =
  mldsa_rv32_shake_absorb_block 168 (layout "mldsa_shake128_absorb") false;;
