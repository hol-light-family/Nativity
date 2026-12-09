(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* The x4 samplers round a 16-byte aligned stack down to 32 bytes.
   There are 336 bytes of scratch below the resulting stack pointer. *)
let MLDSA_UNIFORM_LOCAL_SP_STMT =
 `!base:int32. aligned 16 base ==>
   word_and (word_add base (word 352)) (word 4294967264)=word_add base (word 352) \/
   word_and (word_add base (word 352)) (word 4294967264)=word_add base (word 336)`;;

let MLDSA_UNIFORM_LOCAL_SP = assume_spec MLDSA_UNIFORM_LOCAL_SP_STMT;;
