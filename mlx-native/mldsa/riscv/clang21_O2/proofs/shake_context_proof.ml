(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

let MLDSA_NATIVE_SHAKE128_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake128_init" (layout "mldsa_shake128_init") 204 0;;

let MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake256_init" (layout "mldsa_shake256_init") 204 0;;

let MLDSA_NATIVE_SHAKE128_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake128_release" (layout "mldsa_shake128_release") 208 16;;

let MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake256_release" (layout "mldsa_shake256_release") 208 16;;

let MLDSA_NATIVE_SHAKE128X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake128x4_release" (layout "mldsa_shake128x4_release") 800 16;;

let MLDSA_NATIVE_SHAKE256X4_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_rv32_shake_clear "mldsa_shake256x4_release" (layout "mldsa_shake256x4_release") 800 16;;

let MLDSA_SHAKE128X4_INIT_RETURN  =
  mldsa_rv32_shake_x4_init "mldsa_shake128x4_init" (layout "mldsa_shake128x4_init");;

let MLDSA_SHAKE256X4_INIT_RETURN  =
  mldsa_rv32_shake_x4_init "mldsa_shake256x4_init" (layout "mldsa_shake256x4_init");;
