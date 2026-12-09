(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;

needs "lib/riscv/ntt_loop.ml";;

let RV32_NTT_PAIR_ADDRESS = WORD_RULE
  `word_add (word_add a (word(2*(start+j)))) (word(2*len)):int32 =
   word_add a (word(2*(start+len+j)))`;;
