(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

let MLDSA_NATIVE_SHAKE128X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_x4_squeezeblocks "mldsa_shake128x4_squeezeblocks"
    (layout "mldsa_shake128x4_squeezeblocks") 168 MLDSA_SHAKE128X4_SQUEEZE_LOOP;;

let MLDSA_NATIVE_SHAKE256X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_x4_squeezeblocks "mldsa_shake256x4_squeezeblocks"
    (layout "mldsa_shake256x4_squeezeblocks") 136 MLDSA_SHAKE256X4_SQUEEZE_LOOP;;
