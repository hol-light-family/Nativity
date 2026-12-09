(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeeze_full_blocks.ml";;

(* The scalar uniform sampler starts with five blocks and refills one at a time. *)
let MLDSA_SHAKE128_SQUEEZE168  = assuming_proofs (fun () ->
  mldsa_shake_squeeze_full_blocks 168 (layout "mldsa_shake128_squeeze") 1);;

let MLDSA_SHAKE128_SQUEEZE840  = assuming_proofs (fun () ->
  mldsa_shake_squeeze_full_blocks 168 (layout "mldsa_shake128_squeeze") 5);;
