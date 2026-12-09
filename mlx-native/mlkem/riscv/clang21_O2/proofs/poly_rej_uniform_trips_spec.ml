(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_fields_spec.ml";;

(* t is the first completed group at which the buffer or the output is
   exhausted. Every group strictly before t has room for its first field. *)
let rv32_rej_trips = new_definition
 `rv32_rej_trips off g xs =
    minimal t. t=g \/ 256<=off+LENGTH(rv32_rej_prefix xs t)`;;

let RV32_REJ_TRIPS_STMT =
 `!off g xs. 0<g /\ off<256 ==>
   let t = rv32_rej_trips off g xs in
   0<t /\ t<=g /\ (t=g \/ 256<=off+LENGTH(rv32_rej_prefix xs t)) /\
   (!i. i<t ==> i<g /\ off+LENGTH(rv32_rej_prefix xs i)<256)`;;

let RV32_REJ_TRIPS = assume_spec RV32_REJ_TRIPS_STMT;;

let rv32_rej_written = new_definition
 `rv32_rej_written off xs i = SUB_LIST(0,256-off) (rv32_rej_prefix xs i)`;;

let RV32_REJ_WRITTEN_LEN_STMT =
 `!off xs i. LENGTH(rv32_rej_written off xs i) = MIN (256-off) (LENGTH(rv32_rej_prefix xs i))`;;

let RV32_REJ_WRITTEN_LEN = assume_spec RV32_REJ_WRITTEN_LEN_STMT;;

let RV32_REJ_WRITTEN_BEFORE_STMT =
 `!off g xs i. 0<g /\ off<256 /\ i<rv32_rej_trips off g xs ==>
    rv32_rej_written off xs i = rv32_rej_prefix xs i`;;

let RV32_REJ_WRITTEN_BEFORE = assume_spec RV32_REJ_WRITTEN_BEFORE_STMT;;

let RV32_REJ_MORE_STMT =
 `!off g xs i. 0<g /\ off<256 /\ i<rv32_rej_trips off g xs ==>
    (off+LENGTH(rv32_rej_written off xs (i+1))<256 /\ i+1<g <=>
     i+1<rv32_rej_trips off g xs)`;;

let RV32_REJ_MORE = assume_spec RV32_REJ_MORE_STMT;;

let RV32_REJ_FINISHED_STMT =
 `!off g xs. 0<g /\ off<256 /\ LENGTH xs=2*g ==>
     rv32_rej_written off xs (rv32_rej_trips off g xs) =
       SUB_LIST(0,256-off)(rv32_rej_sample xs)`;;

let RV32_REJ_FINISHED = assume_spec RV32_REJ_FINISHED_STMT;;
