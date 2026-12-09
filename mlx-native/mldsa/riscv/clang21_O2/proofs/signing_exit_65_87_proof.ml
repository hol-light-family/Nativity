(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_exit_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_EXIT_AND_RETURN  =
  mldsa_signing_larger_exit "signature_65_exit" 0xef8c 0xf094 3309 `S7` 5 6
    [0xefa8;0xefd0;0xeffc;0xf028;0xf050];;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_EXIT_AND_RETURN  =
  mldsa_signing_larger_exit "signature_87_exit" 0x138b0 0x139ac 4627 `S6` 7 8
    [0x138c4;0x138ec;0x13918;0x13940;0x13968];;
