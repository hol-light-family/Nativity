(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_byte_spec.ml";;

let MLDSA44_ETA_INITIAL_BYTES  =
  mldsa_rv32_eta2_initial 0;;

let MLDSA44_ETA_REFILL_BYTES  =
  mldsa_rv32_eta2_refill 0;;

let MLDSA65_ETA_INITIAL_BYTES  =
  map (fun(first,disp,raw,ctr,out)->
    let temps,cs = if disp=0 then ["A7";"T0"],["A0",8;"A1",4;"A2",143;"A3",255]
                   else ["T0";"T1"],["A1",8;"A2",4;"A3",143;"A4",255] in
    mldsa_rv32_eta_byte_rule 4 first disp raw ctr out temps cs)
    [0xc798,0,"A6","S8","S3";0xc818,288,"A7","S9","S2";0xc890,576,"A7","S10","T3";
     0xc908,864,"A7","S11","T2"];;

let MLDSA65_ETA_REFILL_BYTES  =
  map (fun(first,ctr,out,temp)->mldsa_rv32_eta_byte_rule 4 first 0 "A1" ctr out
    ["A2";temp] ["S6",8;"S7",4;"S5",143;"S1",255])
    [0xca04,"S8","T5","T0";0xca88,"S9","T3","T0";0xcae8,"S10","A5","T0";0xcb4c,"S11","A4","A5"];;

let MLDSA87_ETA_INITIAL_BYTES  =
  mldsa_rv32_eta2_initial 0x8b0c;;

let MLDSA87_ETA_REFILL_BYTES  =
  mldsa_rv32_eta2_refill 0x8b0c;;
