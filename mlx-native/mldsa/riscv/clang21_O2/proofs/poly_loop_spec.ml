(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "lib/riscv/full.ml";;

needs "lib/riscv/steps.ml";;

(* Both loops advance by four until the pointer reaches a + 1024. *)
let MLDSA_RV32_POLY_LOOP_BRANCH_STMT =
 `!i (a:int32). i < 256
      ==> (~(word_add (word_add a (word (4 * i))) (word 4) =
             word_add a (word 1024)) <=> i + 1 < 256)`;;

let MLDSA_RV32_POLY_LOOP_BRANCH = assume_spec MLDSA_RV32_POLY_LOOP_BRANCH_STMT;;
