(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s_44_spec.ml";;

let MLDSA44_KEYPAIR_PACK_S2 =
  mldsa44_keypair_pack_s true 0x99d4;;

let MLDSA44_KEYPAIR_PACK_S1 =
  mldsa44_keypair_pack_s false 0x9a44;;
