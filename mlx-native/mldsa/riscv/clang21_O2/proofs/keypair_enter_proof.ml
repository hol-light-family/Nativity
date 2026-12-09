(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_enter_spec.ml";;

let MLDSA44_KEYPAIR_ENTER =
  mldsa_rv32_keypair_enter 44 (layout "mldsa44_keypair_internal") 0x97c8 2416;;

let MLDSA65_KEYPAIR_ENTER =
  mldsa_rv32_keypair_enter 65 (layout "mldsa65_keypair_internal") 0xe0fc 3440;;

let MLDSA87_KEYPAIR_ENTER =
  mldsa_rv32_keypair_enter 87 (layout "mldsa87_keypair_internal") 0x129b8 5488;;
