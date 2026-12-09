(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/dec_select_spec.ml";;

let MLKEM512_DEC_SELECT = RV32_DEC_SELECT_RULE 2;;

let MLKEM768_DEC_SELECT = RV32_DEC_SELECT_RULE 3;;

let MLKEM1024_DEC_SELECT = RV32_DEC_SELECT_RULE 4;;
