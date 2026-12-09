(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeeze_full_blocks.ml";;

let MLDSA_SHAKE256_SQUEEZE680  = assuming_proofs (fun () ->
  mldsa_shake_squeeze_full_blocks 136 (layout "mldsa_shake256_squeeze") 5);;
