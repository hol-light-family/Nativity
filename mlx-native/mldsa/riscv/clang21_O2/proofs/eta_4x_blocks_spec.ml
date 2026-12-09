(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_stream_spec.ml";;

let mldsa_rv32_eta_prefix = new_definition
 `mldsa_rv32_eta_prefix eta M k =
    mldsa_rv32_eta_words eta 0 (mld_shake256_stream 66 M) (2*(136*k))`;;

let mldsa_rv32_eta_prefix_count = new_definition
 `mldsa_rv32_eta_prefix_count D k=mldsa_rv32_eta_count 0 D (136*k)`;;

let mldsa_rv32_eta_block_bits = new_definition
 `mldsa_rv32_eta_block_bits D k n=
    SUB_LIST(2*(136*k),2*MIN (136*n) (LENGTH(D:bool list) DIV 2-136*k)) D`;;

let mldsa_rv32_eta_state = new_definition
 `mldsa_rv32_eta_state M k=keccak_squeeze k (mld_keccak_absorb_once 136 31 66 M)`;;

let mldsa_rv32_eta_block = new_definition
 `mldsa_rv32_eta_block M k n=mldsa_rv32_squeeze_blocks 136 (mldsa_rv32_eta_state M k) n`;;

let MLDSA_ETA_PREFIX_COUNT_STMT =
 `!eta M D k. mld_rej_eta_terminates eta (mld_shake256_stream 66 M) /\
      mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 M)=D ==>
      LENGTH(mldsa_rv32_eta_prefix eta M k)=mldsa_rv32_eta_prefix_count D k`;;

let MLDSA_ETA_PREFIX_COUNT = assume_spec MLDSA_ETA_PREFIX_COUNT_STMT;;

let MLDSA_ETA_PREFIX_BOUND_STMT =
 `!D k. mldsa_rv32_eta_prefix_count D k<=256`;;

let MLDSA_ETA_PREFIX_BOUND = assume_spec MLDSA_ETA_PREFIX_BOUND_STMT;;

(* The slices used in one invocation of the pass give both the length
   of its scanned prefix and its final counter. The counters, guard
   and next trace can all be chosen before introducing the input seed. *)
let MLDSA_ETA_BLOCK_MODEL_STMT =
 `!eta M D k n. mld_rej_eta_terminates eta (mld_shake256_stream 66 M) /\
      mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 M)=D ==>
    let c=mldsa_rv32_eta_prefix_count D k in let ds=mldsa_rv32_eta_block_bits D k n in
    let b=mldsa_rv32_buffer_byte (mldsa_rv32_eta_block M k n) in
    mld_rej_eta_declass eta 256 c b (136*n)=ds /\
    mldsa_rv32_eta_count c ds (LENGTH ds DIV 2)=mldsa_rv32_eta_prefix_count D (k+n) /\
    APPEND (mldsa_rv32_eta_prefix eta M k) (mldsa_rv32_eta_words eta c b (2*(LENGTH ds DIV 2)))=
      mldsa_rv32_eta_prefix eta M (k+n)`;;

let MLDSA_ETA_BLOCK_MODEL = assume_spec MLDSA_ETA_BLOCK_MODEL_STMT;;

let MLDSA_ETA_PREFIX_DONE_STMT =
 `!eta M D k. mld_rej_eta_terminates eta (mld_shake256_stream 66 M) /\
    mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 M)=D /\
    mldsa_rv32_eta_prefix_count D k=256 ==>
    mldsa_rv32_eta_prefix eta M k=list_of_seq (mld_rej_eta_poly eta (mld_shake256_stream 66 M)) 256`;;

let MLDSA_ETA_PREFIX_DONE = assume_spec MLDSA_ETA_PREFIX_DONE_STMT;;
