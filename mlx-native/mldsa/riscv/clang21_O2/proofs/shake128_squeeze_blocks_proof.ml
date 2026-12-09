(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake128_squeeze_blocks_spec.ml";;

let MLDSA_SHAKE128_SQUEEZE168  =
  mldsa_shake_squeeze_full_blocks 168 (layout "mldsa_shake128_squeeze") 1;;

let MLDSA_SHAKE128_SQUEEZE840  =
  mldsa_shake_squeeze_full_blocks 168 (layout "mldsa_shake128_squeeze") 5;;
