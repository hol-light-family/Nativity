(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_z_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_AND_NORM_GATE  =
  mldsa_signing_z44 0 0xa3c0 [0xa3e0;0xa400;0xa414;0xa438;0xa458;0xa46c]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_NORM_GATE `\(sp:int32) (s:riscvstate). T`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_AND_NORM_GATE  =
  mldsa_signing_z44 1 0xa4ac [0xa4c4;0xa4e4;0xa4f8;0xa51c;0xa53c;0xa550]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_NORM_GATE
    `\sp s. read S11 s = word_add sp (word 0x2420)`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_AND_NORM_GATE  =
  mldsa_signing_z44 2 0xa590 [0xa5a8;0xa5c8;0xa5dc;0xa5f8;0xa618;0xa62c]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_NORM_GATE
    `\sp s. read(memory :> bytes32(word_add sp (word 24))) s = word_add sp (word 0x2820) /\
            read(memory :> bytes32(word_add sp (word 20))) s = word_add sp (word 0xa420)`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_AND_NORM_GATE  =
  mldsa_signing_z44 3 0xa66c [0xa684;0xa6a4;0xa6b8;0xa6d4;0xa6f4;0xa708]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_NORM_GATE
    `\sp s. read(memory :> bytes32(word_add sp (word 16))) s = word_add sp (word 0x2c20) /\
            read(memory :> bytes32(word_add sp (word 12))) s = word_add sp (word 0xa820)`;;
