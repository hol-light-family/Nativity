(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_eta_buffer_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_spec.ml";;

let MLDSA_ETA_STREAM_BYTES_STMT =
 `!M k n j. j<136*n ==>
    mldsa_rv32_buffer_byte
      (mldsa_rv32_squeeze_blocks 136 (keccak_squeeze k (mld_keccak_absorb_once 136 31 66 M)) n) j =
    mld_shake256_stream 66 M (136*k+j)`;;

let MLDSA_ETA_STREAM_BYTES = assume_spec MLDSA_ETA_STREAM_BYTES_STMT;;

let MLDSA_ETA_LIST_CONG_STMT =
 `!eta b c L n. (!j. j<L ==> b j=c j) /\ n<=2*L ==>
    mld_rej_eta_list eta b n=mld_rej_eta_list eta c n`;;

let MLDSA_ETA_LIST_CONG = assume_spec MLDSA_ETA_LIST_CONG_STMT;;

let MLDSA_ETA_PASS_CONG_STMT =
 `!eta off b c L. (!j. j<L ==> b j=c j) ==>
    mld_rej_eta_bytes eta 256 off b L=mld_rej_eta_bytes eta 256 off c L /\
    mld_rej_eta_declass eta 256 off b L=mld_rej_eta_declass eta 256 off c L /\
    mld_rej_eta_ctr eta 256 off b L=mld_rej_eta_ctr eta 256 off c L`;;

let MLDSA_ETA_PASS_CONG = assume_spec MLDSA_ETA_PASS_CONG_STMT;;

let MLDSA_ETA_WORDS_EL_STMT =
 `!eta off b n i. i<LENGTH(mldsa_rv32_eta_words eta off b n) ==>
     EL i (mldsa_rv32_eta_words eta off b n)=EL i (mld_rej_eta_list eta b n)`;;

let MLDSA_ETA_WORDS_EL = assume_spec MLDSA_ETA_WORDS_EL_STMT;;

(* At t bytes, the old prefix contains the first 256 accepted nibbles,
   or all accepted nibbles if fewer. A refill accepts at most the
   remaining space. D records the acceptance bits for each examined byte. *)
let MLDSA_ETA_STREAM_PASS_STMT =
 `!eta f b t L off. (!j. j<L ==> b j=f(t+j)) /\ mld_rej_eta_terminates eta f /\
      off=LENGTH(mldsa_rv32_eta_words eta 0 f (2*t)) ==>
    let D=mld_poly_uniform_eta_declass eta f in let g=mld_rej_eta_bytes eta 256 off b L in
    mld_rej_eta_declass eta 256 off b L=SUB_LIST(2*t,2*MIN L (LENGTH D DIV 2 - t)) D /\
    mld_rej_eta_ctr eta 256 off b L=LENGTH(mldsa_rv32_eta_words eta 0 f (2*(t+L))) /\
    APPEND (mldsa_rv32_eta_words eta 0 f (2*t)) (mldsa_rv32_eta_words eta off b (2*g))=
      mldsa_rv32_eta_words eta 0 f (2*(t+L))`;;

let MLDSA_ETA_STREAM_PASS = assume_spec MLDSA_ETA_STREAM_PASS_STMT;;

let MLDSA_ETA_STREAM_DONE_STMT =
 `!eta f k. mld_rej_eta_terminates eta f /\ mld_poly_uniform_eta_nblocks eta f<=k ==>
    mldsa_rv32_eta_words eta 0 f (2*136*((if eta=2 then 1 else 2)+k)) =
      list_of_seq (mld_rej_eta_poly eta f) 256`;;

let MLDSA_ETA_STREAM_DONE = assume_spec MLDSA_ETA_STREAM_DONE_STMT;;

let MLDSA_ETA_SHAKE_BLOCK_PASS_STMT =
 `!eta M k n. let f=mld_shake256_stream 66 M in
    let b=mldsa_rv32_buffer_byte (mldsa_rv32_squeeze_blocks 136
      (keccak_squeeze k (mld_keccak_absorb_once 136 31 66 M)) n) in
    let old=mldsa_rv32_eta_words eta 0 f (2*(136*k)) in let off=LENGTH old in
    let D=mld_poly_uniform_eta_declass eta f in let g=mld_rej_eta_bytes eta 256 off b (136*n) in
    mld_rej_eta_terminates eta f ==>
    mld_rej_eta_declass eta 256 off b (136*n)=SUB_LIST(2*(136*k),2*MIN (136*n) (LENGTH D DIV 2-136*k)) D /\
    mld_rej_eta_ctr eta 256 off b (136*n)=LENGTH(mldsa_rv32_eta_words eta 0 f (2*(136*(k+n)))) /\
    APPEND old (mldsa_rv32_eta_words eta off b (2*g))=mldsa_rv32_eta_words eta 0 f (2*(136*(k+n)))`;;

let MLDSA_ETA_SHAKE_BLOCK_PASS = assume_spec MLDSA_ETA_SHAKE_BLOCK_PASS_STMT;;
