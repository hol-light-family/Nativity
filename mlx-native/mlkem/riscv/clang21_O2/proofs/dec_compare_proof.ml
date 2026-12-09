(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/dec_compare_spec.ml";;

let MLKEM512_DEC_HASH_COMPARE = RV32_DEC_COMPARE_RULE 2 false;;

let MLKEM512_DEC_CIPHERTEXT_COMPARE = RV32_DEC_COMPARE_RULE 2 true;;

let MLKEM768_DEC_HASH_COMPARE = RV32_DEC_COMPARE_RULE 3 false;;

let MLKEM768_DEC_CIPHERTEXT_COMPARE = RV32_DEC_COMPARE_RULE 3 true;;

let MLKEM1024_DEC_HASH_COMPARE = RV32_DEC_COMPARE_RULE 4 false;;

let MLKEM1024_DEC_CIPHERTEXT_COMPARE = RV32_DEC_COMPARE_RULE 4 true;;
