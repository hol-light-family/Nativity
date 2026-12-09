(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_loop_spec.ml";;

let MLDSA_SHAKE256_ABSORB_REPEAT_LOOP  =
  mldsa_rv32_absorb_loop 136 (layout "mldsa_shake256_absorb") MLDSA_SHAKE256_ABSORB_REPEAT_BLOCK;;

let MLDSA_SHAKE128_ABSORB_REPEAT_LOOP  =
  mldsa_rv32_absorb_loop 168 (layout "mldsa_shake128_absorb") MLDSA_SHAKE128_ABSORB_REPEAT_BLOCK;;
