(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_contract.ml";;

let RV32_INDCPA_KEYPAIR_FULL_STMT k depth =
  let sym = "mlkem" ^ string_of_int(256*k) in
  vsubst[parse_term sym,`params:num#num#num#num#num`;mk_small_numeral k,`k:num`;
         mk_small_numeral(layout(sym ^ "_indcpa_keypair_derand")),`entry:num`;
         mk_small_numeral(384*k),`pre:num`;mk_small_numeral(384*k+32),`pksize:num`;mk_small_numeral depth,`depth:num`]
    `!mf mc mr ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
       rv32_indcpa_keypair_derand_full_contract params k entry pre pksize depth mf mc mr ea el ev`;;
