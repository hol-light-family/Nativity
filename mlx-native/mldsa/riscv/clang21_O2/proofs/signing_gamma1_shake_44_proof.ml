(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_shake_44_spec.ml";;

let MLDSA_SIGNING_GAMMA1_STREAM_BYTE = prove
 (MLDSA_SIGNING_GAMMA1_STREAM_BYTE_STMT,
  SIMP_TAC[mld_shake256_stream;MLDSA_X4_SQUEEZE_BLOCK_BYTE;ARITH]);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_44_CLANG21_O2_SHAKE  =
  mldsa_signing_gamma1_shake "sign_gamma1_shake" 0x8790 false;;
