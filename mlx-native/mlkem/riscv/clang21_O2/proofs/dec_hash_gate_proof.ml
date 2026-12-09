(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/dec_hash_gate_spec.ml";;

let RV32_DEC_HASH_BRANCH = prove
 (RV32_DEC_HASH_BRANCH_STMT, BITBLAST_TAC);;

let MLKEM512_DEC_HASH_GATE = DEC_GATE_RULE true 2;;

let MLKEM768_DEC_HASH_GATE = DEC_GATE_RULE true 3;;

let MLKEM1024_DEC_HASH_GATE = DEC_GATE_RULE true 4;;

let MLKEM512_DEC_HASH_GATE_CORRECT = DEC_GATE_RULE false 2;;

let MLKEM768_DEC_HASH_GATE_CORRECT = DEC_GATE_RULE false 3;;

let MLKEM1024_DEC_HASH_GATE_CORRECT = DEC_GATE_RULE false 4;;
