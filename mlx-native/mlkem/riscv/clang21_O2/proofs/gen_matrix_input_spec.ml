(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k2_spec.ml";;

let RV32_GEN_MATRIX_INPUT_STMT =
 `!a (rho:byte list) hi lo s:riscvstate. hi<256 /\ lo<256 /\ LENGTH rho=32 /\
    val(read(memory :> bytes256 a) s)=num_of_bytelist rho /\
    read(memory :> bytes16(word_add a (word 32))) s=word(lo+256*hi)
    ==> read(memory :> bytes(a,34)) s=num_of_bytelist(APPEND rho [word lo;word hi])`;;

let RV32_GEN_MATRIX_INPUT = assume_spec RV32_GEN_MATRIX_INPUT_STMT;;
