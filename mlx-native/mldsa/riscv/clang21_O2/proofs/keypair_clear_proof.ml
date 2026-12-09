(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_clear_spec.ml";;

let MLDSA44_KEYPAIR_CLEAR_AND_RETURN  =
  mldsa_rv32_keypair_clear 44 4 0x9b30 [0x9b40;0x9b5c;0x9b78;0x9b94] 0x9bd8;;

let MLDSA65_KEYPAIR_CLEAR_AND_RETURN  =
  mldsa_rv32_keypair_clear 65 5 0xe4b8 [0xe4c8;0xe4e4;0xe500;0xe528] 0xe578;;

let MLDSA87_KEYPAIR_CLEAR_AND_RETURN  =
  mldsa_rv32_keypair_clear 87 7 0x12e00 [0x12e14;0x12e30;0x12e4c;0x12e74] 0x12ec4;;
