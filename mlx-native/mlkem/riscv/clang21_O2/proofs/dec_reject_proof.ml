(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/dec_reject_spec.ml";;

let MLKEM512_DEC_INVALID_HASH = DEC_REJECT_RULE 2;;

let MLKEM768_DEC_INVALID_HASH = DEC_REJECT_RULE 3;;

let MLKEM1024_DEC_INVALID_HASH = DEC_REJECT_RULE 4;;
