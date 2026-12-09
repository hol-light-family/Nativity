(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_w1_88_spec.ml";;

let MLDSA_NATIVE_POLYW1_PACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_w1_88 true;;

let MLDSA_NATIVE_POLYW1_UNPACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_w1_88 false;;
