(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/eta_4x_loopstate.ml";;

(* k counts all squeezed blocks, including the initial one or two.
   The first complete block is determined solely by the declassified
   length of the four consumed nibble streams. *)
let mldsa_rv32_eta_rounds = new_definition
 `mldsa_rv32_eta_rounds (D:num->bool list)=
    (MAX (MAX (LENGTH(D 0)) (LENGTH(D 1))) (MAX (LENGTH(D 2)) (LENGTH(D 3)))+271) DIV 272`;;

let MLDSA_ETA_ACTIVE_LANE_STMT =
 `!eta f D k. mld_rej_eta_terminates eta f /\ mld_poly_uniform_eta_declass eta f=D ==>
      (mldsa_rv32_eta_prefix_count D k<256 <=> 272*k<LENGTH(D:bool list))`;;

let MLDSA_ETA_ACTIVE_LANE = assume_spec MLDSA_ETA_ACTIVE_LANE_STMT;;

let MLDSA_ETA_ACTIVE_ROUNDS_STMT =
 `!eta M D k. (!j. j<4 ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (M j)) /\
    mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (M j))=D j) ==>
    (mldsa_rv32_eta_active D k <=> k<mldsa_rv32_eta_rounds D)`;;

let MLDSA_ETA_ACTIVE_ROUNDS = assume_spec MLDSA_ETA_ACTIVE_ROUNDS_STMT;;
