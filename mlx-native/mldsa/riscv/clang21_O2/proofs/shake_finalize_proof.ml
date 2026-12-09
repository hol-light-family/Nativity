(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

let MLDSA_NATIVE_SHAKE128_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_finalize "mldsa_shake128_finalize" (layout "mldsa_shake128_finalize") 168;;

let MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_finalize "mldsa_shake256_finalize" (layout "mldsa_shake256_finalize") 136;;
