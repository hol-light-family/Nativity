(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_decode_65_87_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_65_CLANG21_O2_DECODE  =
  mldsa_signing_decode19 "sign_gamma1_decode_scalar_65" 0xccc8 2 false;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_DECODE  =
  mldsa_signing_gamma1_decode4 65 [0xcf58;0xcfc0;0xd02c;0xd0a0];;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_DECODE  =
  mldsa_signing_gamma1_decode4 87 [0x11304;0x1136c;0x113d8;0x1144c];;
