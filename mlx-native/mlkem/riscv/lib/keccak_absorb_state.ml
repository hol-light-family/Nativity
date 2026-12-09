(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "spec/fips202/fips202.ml";;

(* P is the message with its domain and terminal padding. Absorb the full
   message blocks and XOR the padded last block before the final permutation. *)
let keccak_absorb_once_state = new_definition
 `keccak_absorb_once_state r p mlen M =
    let P = M + 2 EXP (8 * mlen) * num_of_bytelist(keccak_pad r p mlen) in
    word_xor (keccak_absorb r P (mlen DIV r))
             (word(P DIV 2 EXP (8 * r * (mlen DIV r)) MOD 2 EXP (8 * r)))`;;
