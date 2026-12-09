(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_eta_calls_spec.ml";;

let MLDSA44_KEYPAIR_ETA_CALL_1  =
  mldsa_rv32_keypair_eta_call 44 0x997c 0x99d0
  [4;5;6;7] mldsa_eta_buffers [`S1`,`sk:int32`] true;;

let MLDSA44_KEYPAIR_ETA_CALL_2  =
  mldsa_rv32_keypair_eta_call 44 0x9a14 0x9a40
  [0;1;2;3] mldsa_eta_buffers (mldsa_eta_saved 0x10c0) false;;

let MLDSA65_KEYPAIR_ETA_CALL_1  =
  mldsa_rv32_keypair_eta_call 65 0xe298 0xe2ec
  [7;8;9;10] mldsa_eta_buffers [`S1`,`sk:int32`] true;;

let MLDSA65_KEYPAIR_ETA_CALL_2  =
  mldsa_rv32_keypair_eta_call 65 0xe330 0xe368
  [4;5;6;255] [4128;32;1056;2080] (map (uncurry mldsa_eta_local) [`S10`,32;`S6`,1056;`S5`,2080;`S8`,0x14c0]) false;;

let MLDSA65_KEYPAIR_ETA_CALL_3  =
  mldsa_rv32_keypair_eta_call 65 0xe39c 0xe3c8
  [0;1;2;3] mldsa_eta_buffers (mldsa_eta_saved 0x14c0) false;;

let MLDSA87_KEYPAIR_ETA_CALL_1  =
  mldsa_rv32_keypair_eta_call 87 0x12b54 0x12bac
  [11;12;13;14] mldsa_eta_buffers [`S1`,`sk:int32`] true;;

let MLDSA87_KEYPAIR_ETA_CALL_2  =
  mldsa_rv32_keypair_eta_call 87 0x12bf0 0x12c1c
  [7;8;9;10] mldsa_eta_buffers (mldsa_eta_saved 0x1cc0) false;;

let MLDSA87_KEYPAIR_ETA_CALL_3  =
  mldsa_rv32_keypair_eta_call 87 0x12c60 0x12cac
  [4;5;6;255] [4128;5152;6176;32] (map (uncurry mldsa_eta_local) [`S2`,32;`S8`,0x1cc0]) false;;

let MLDSA87_KEYPAIR_ETA_CALL_4  =
  mldsa_rv32_keypair_eta_call 87 0x12ce0 0x12d08
  [0;1;2;3] mldsa_eta_buffers ((`S7`,`word 3:int32`)::mldsa_eta_saved 0x1cc0) false;;
