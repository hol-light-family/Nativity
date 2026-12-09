(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake256_spec.ml";;

let MLDSA_SHAKE256_SHORT_OUTPUT_IMAGE_FULL  =
  mldsa_rv32_shake256_first_output false MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
