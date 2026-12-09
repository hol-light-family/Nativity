(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_unpack_65_87_spec.ml";;

let MLDSA_SIGNING_GAMMA1_READ_640 = prove
 (MLDSA_SIGNING_GAMMA1_READ_640_STMT,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GSYM MLDSA_SIGNING_GAMMA1_STREAM_BYTE;ARITH_RULE `j<640 ==> j<680`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(SPECL [`a:int32`;`680`;
    `mldsa_rv32_squeeze_blocks 136 (mld_keccak_absorb_once 136 31 66 M) 5`] READ_MEMORY_BYTES8_OF_NUM) THEN ASM_ARITH_TAC);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_UNPACK  =
  mldsa_signing_gamma1_unpack_wide "sign_gamma_decode_four_65" 0xcf48 0xd0fc
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_DECODE;;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_UNPACK  =
  mldsa_signing_gamma1_unpack_wide "sign_gamma_decode_four_87" 0x112f4 0x114a8
    MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_DECODE;;
