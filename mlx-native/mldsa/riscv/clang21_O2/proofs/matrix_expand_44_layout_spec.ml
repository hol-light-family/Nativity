(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_stream_spec.ml";;

let MLDSA_RV32_MATRIX_SEED34_STMT =
 `!s:riscvstate p rho row col. row<256 /\ col<256 /\ read(memory :> bytes(p,32)) s=rho /\
    read(memory :> bytes16(word_add p (word 32))) s=word(col+256*row) ==>
    read(memory :> bytes(p,34)) s=mld_matrix_seed rho row col`;;

let MLDSA_RV32_MATRIX_SEED34 = assume_spec MLDSA_RV32_MATRIX_SEED34_STMT;;

let MLDSA_RV32_READ_POLY_COEFF_STMT =
 `!a (P:num->int32) k s:riscvstate. read(memory :> bytes(a,1024)) s=num_of_wordlist(list_of_seq P 256) /\ k<256 ==>
    read(memory :> bytes32(word_add a (word(4*k)))) s=P k`;;

let MLDSA_RV32_READ_POLY_COEFF = assume_spec MLDSA_RV32_READ_POLY_COEFF_STMT;;

let MLDSA44_MATRIX_LAYOUT_STMT =
 `!mat rho s:riscvstate.
    (!r c. r<4 /\ c<4 ==>
      read(memory :> bytes(word_add mat (word(1024*(4*r+c))),1024)) s =
         num_of_wordlist(list_of_seq (mld_poly_uniform(mld_matrix_seed rho r c)) 256))
    ==> !i. i<4096 ==> read(memory :> bytes32(word_add mat (word(4*i)))) s=mld_polyvec_matrix_expand 4 rho i`;;

let MLDSA44_MATRIX_LAYOUT = assume_spec MLDSA44_MATRIX_LAYOUT_STMT;;
