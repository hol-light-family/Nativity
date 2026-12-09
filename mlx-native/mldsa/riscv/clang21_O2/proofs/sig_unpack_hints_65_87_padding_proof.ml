(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_padding_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_65_PADDING_RESULT  =
  mldsa_sig_unpack_hints_padding_result
    MLDSA_HINT_COUNT65_EXEC
    6 55 3248 0xc478 0xc49c 0xc4f4 0xc4f8;;

let MLDSA_SIG_UNPACK_HINTS_87_PADDING_RESULT  =
  mldsa_sig_unpack_hints_padding_result
    MLDSA_HINT_COUNT87_EXEC
    8 75 4544 0x108b4 0x108dc 0x10938 0x1093c;;
