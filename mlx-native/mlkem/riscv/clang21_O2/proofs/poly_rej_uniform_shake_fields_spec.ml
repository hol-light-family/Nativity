(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_stream_spec.ml";;
needs "mlkem/riscv/lib/keccak_absorb_state.ml";;

let rv32_rej_xof_state = new_definition
 `rv32_rej_xof_state b n = keccak_squeeze n (keccak_absorb_once_state 168 31 34 (num_of_bytelist b))`;;

let RV32_REJ_XOF_NEXT_STMT =
 `!b n. keccak_f1600(rv32_rej_xof_state b n) = rv32_rej_xof_state b (SUC n)`;;

let RV32_REJ_XOF_NEXT = assume_spec RV32_REJ_XOF_NEXT_STMT;;

let RV32_REJ_XOF_BLOCK_STMT =
 `!b n. LENGTH b=34 ==> val(rv32_rej_xof_state b (n+1)) MOD 2 EXP 1344 =
    num_of_bytelist(list_of_seq (\i. shake128 b (168*n+i)) 168)`;;

let RV32_REJ_XOF_BLOCK = assume_spec RV32_REJ_XOF_BLOCK_STMT;;

let RV32_REJ_PACKED_FIELDS_STMT =
 `!f:num->byte. !n k. 8*n=12*k ==>
   num_of_wordlist(wordlist_of_num k (num_of_bytelist(list_of_seq f n)):(12 word)list) =
   num_of_bytelist(list_of_seq f n)`;;

let RV32_REJ_PACKED_FIELDS = assume_spec RV32_REJ_PACKED_FIELDS_STMT;;

let RV32_REJ_INITIAL_FIELDS_STMT =
 `!a b s:riscvstate. LENGTH b=34 /\
    read(memory :> bytes(a,168)) s = val(rv32_rej_xof_state b 1) MOD 2 EXP 1344 /\
    read(memory :> bytes(word_add a (word 168),168)) s = val(rv32_rej_xof_state b 2) MOD 2 EXP 1344 /\
    read(memory :> bytes(word_add a (word 336),168)) s = val(rv32_rej_xof_state b 3) MOD 2 EXP 1344
    ==> read(memory :> bytes(a,504)) s = num_of_wordlist(rv32_rej_stream_fields b 0)`;;

let RV32_REJ_INITIAL_FIELDS = assume_spec RV32_REJ_INITIAL_FIELDS_STMT;;

let RV32_REJ_REFILL_FIELDS_STMT =
 `!a b n s:riscvstate. LENGTH b=34 /\
    read(memory :> bytes(a,168)) s = val(rv32_rej_xof_state b ((3+n)+1)) MOD 2 EXP 1344
    ==> read(memory :> bytes(a,168)) s = num_of_wordlist(rv32_rej_refill_fields b n)`;;

let RV32_REJ_REFILL_FIELDS = assume_spec RV32_REJ_REFILL_FIELDS_STMT;;
