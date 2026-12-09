(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_spec.ml";;

let MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_absorb
  "mldsa_shake256_absorb" 136 (layout "mldsa_shake256_absorb")
    MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL
  MLDSA_SHAKE256_ABSORB_FIRST_BLOCK MLDSA_SHAKE256_ABSORB_REPEAT_LOOP;;

let MLDSA_NATIVE_SHAKE128_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_absorb
  "mldsa_shake128_absorb" 168 (layout "mldsa_shake128_absorb")
    MLDSA_SHAKE128_ABSORB_SHORT_IMAGE_FULL
  MLDSA_SHAKE128_ABSORB_FIRST_BLOCK MLDSA_SHAKE128_ABSORB_REPEAT_LOOP;;
