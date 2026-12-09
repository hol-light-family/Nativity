(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_x4_lane_spec.ml";;

let MLDSA_X4_EXTRACT_LANES  =
  map (fun (entry,st,buf,stop,tmp) ->
  mldsa_rv32_x4_byte_lane false MLDSA_X4_EXTRACT_EXEC entry st buf stop [tmp])
  [0x4e94,`A7`,`A1`,`T0`,`T1`; 0x4eb4,`A1`,`A2`,`A5`,`A7`;
   0x4ed0,`A1`,`A3`,`A2`,`A5`; 0x4eec,`A0`,`A4`,`A6`,`A1`];;

let MLDSA_X4_XOR_LANES  =
  map (fun (entry,st,buf,stop,x,y) ->
  mldsa_rv32_x4_byte_lane true MLDSA_X4_XOR_EXEC entry st buf stop [x;y])
  [0x4f14,`A7`,`A1`,`T0`,`T1`,`T2`; 0x4f3c,`A1`,`A2`,`A7`,`T0`,`T1`;
   0x4f64,`A1`,`A3`,`A2`,`A7`,`T0`; 0x4f8c,`A5`,`A4`,`A6`,`A0`,`A1`];;
