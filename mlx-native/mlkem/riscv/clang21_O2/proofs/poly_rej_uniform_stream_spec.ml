(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_fields_spec.ml";;
needs "spec/fips202/properties/keccak_fips202.ml";;

(* The Arm proofs of the stream identities apply unchanged at RV32. *)
let RV32_REJ_SPONGE_STMT =
 `!(m:byte list) k n.
        n <= 168
        ==> num_of_bytelist(list_of_seq (\j. shake128 m (168 * k + j)) n) =
            val(keccak_squeeze (k + 1)
                 (word_xor
                   (keccak_absorb 168
                     (num_of_bytelist m +
                      2 EXP (8 * LENGTH m) *
                      num_of_bytelist(keccak_pad 168 0x1F (LENGTH m)))
                     (LENGTH m DIV 168))
                   (word((num_of_bytelist m +
                          2 EXP (8 * LENGTH m) *
                          num_of_bytelist(keccak_pad 168 0x1F (LENGTH m))) DIV
                         2 EXP (8 * 168 * LENGTH m DIV 168) MOD
                         2 EXP (8 * 168))))) MOD 2 EXP (8 * n)`;;

let RV32_REJ_SPONGE = assume_spec RV32_REJ_SPONGE_STMT;;

let RV32_REJ_XOF_BLOCKS_STMT =
 `!(f:num->byte) n.
        num_of_bytelist(list_of_seq f (168 * n)) =
        nsum {i | i < n}
         (\i. 2 EXP (8 * 168 * i) *
              num_of_bytelist(list_of_seq (\j. f(168 * i + j)) 168))`;;

let RV32_REJ_XOF_BLOCKS = assume_spec RV32_REJ_XOF_BLOCKS_STMT;;

let RV32_REJ_SHAKE128_BLOCKS_STMT =
 `!(m:byte list) b.
        num_of_bytelist(list_of_seq (shake128 m) (168 * b)) =
        nsum {i | i < b}
         (\i. 2 EXP (8 * 168 * i) *
              val(keccak_squeeze (i + 1)
                   (word_xor
                     (keccak_absorb 168
                       (num_of_bytelist m +
                        2 EXP (8 * LENGTH m) *
                        num_of_bytelist(keccak_pad 168 0x1F (LENGTH m)))
                       (LENGTH m DIV 168))
                     (word((num_of_bytelist m +
                            2 EXP (8 * LENGTH m) *
                            num_of_bytelist(keccak_pad 168 0x1F (LENGTH m)))
                           DIV 2 EXP (8 * 168 * LENGTH m DIV 168) MOD
                           2 EXP (8 * 168))))) MOD 2 EXP (8 * 168))`;;

let RV32_REJ_SHAKE128_BLOCKS = assume_spec RV32_REJ_SHAKE128_BLOCKS_STMT;;

let RV32_KECCAK_SQUEEZE_ADD_STMT =
 `!m n (S:1600 word).
        keccak_squeeze m (keccak_squeeze n S) = keccak_squeeze (m + n) S`;;

let RV32_KECCAK_SQUEEZE_ADD = assume_spec RV32_KECCAK_SQUEEZE_ADD_STMT;;

let RV32_REJ_WORDLIST_OF_NUM_ADD_STMT =
 `!m n x. wordlist_of_num (m + n) x:(N word)list =
           APPEND (wordlist_of_num m x)
                  (wordlist_of_num n (x DIV 2 EXP (dimindex(:N) * m)))`;;

let RV32_REJ_WORDLIST_OF_NUM_ADD = prove
 (RV32_REJ_WORDLIST_OF_NUM_ADD_STMT,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; wordlist_of_num; APPEND; MULT_CLAUSES; EXP;
              DIV_1] THEN
  ASM_REWRITE_TAC[CONS_11; DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `d + d * m = d * SUC m`]);;

let RV32_REJ_WORDLIST_APPEND_STMT =
 `!(f:num->byte) m n.
        8 * m = 12 * n
        ==> wordlist_of_num (n + 112)
             (num_of_bytelist(list_of_seq f (m + 168))):(12 word)list =
            APPEND (wordlist_of_num n (num_of_bytelist(list_of_seq f m)))
                   (wordlist_of_num 112
                     (num_of_bytelist(list_of_seq (\i. f(m + i)) 168)))`;;

let RV32_REJ_WORDLIST_APPEND = assume_spec RV32_REJ_WORDLIST_APPEND_STMT;;

let RV32_REJ_FIELDS_SUC_STMT =
 `!(f:num->byte) j.
        wordlist_of_num (336 + 112 * (j + 1))
         (num_of_bytelist(list_of_seq f (504 + 168 * (j + 1)))):(12 word)list =
        APPEND
         (wordlist_of_num (336 + 112 * j)
           (num_of_bytelist(list_of_seq f (504 + 168 * j))))
         (wordlist_of_num 112
           (num_of_bytelist(list_of_seq (\i. f((504 + 168 * j) + i)) 168)))`;;

let RV32_REJ_FIELDS_SUC = assume_spec RV32_REJ_FIELDS_SUC_STMT;;

let RV32_REJX4_SAMPLE_SUC_STMT =
 `!(f:num->byte) j.
        SUB_LIST(0,256)
         (rv32_rej_sample(wordlist_of_num (336 + 112 * (j + 1))
            (num_of_bytelist(list_of_seq f (504 + 168 * (j + 1)))))) =
        APPEND
         (SUB_LIST(0,256)
           (rv32_rej_sample(wordlist_of_num (336 + 112 * j)
              (num_of_bytelist(list_of_seq f (504 + 168 * j))))))
         (SUB_LIST(0,256 -
                   MIN 256 (LENGTH(rv32_rej_sample(wordlist_of_num (336 + 112 * j)
                     (num_of_bytelist(list_of_seq f (504 + 168 * j)))))))
           (rv32_rej_sample(wordlist_of_num 112
              (num_of_bytelist
                (list_of_seq (\i. f((504 + 168 * j) + i)) 168)))))`;;

let RV32_REJX4_SAMPLE_SUC = assume_spec RV32_REJX4_SAMPLE_SUC_STMT;;

needs "mlkem/riscv/lib/mlkem_native.ml";;

let rv32_rej_stream_fields = new_definition
 `rv32_rej_stream_fields b j = wordlist_of_num (336+112*j)
   (num_of_bytelist(list_of_seq (shake128 b) (504+168*j))):(12 word)list`;;

let rv32_rej_refill_fields = new_definition
 `rv32_rej_refill_fields b j = wordlist_of_num 112
   (num_of_bytelist(list_of_seq (\i. shake128 b ((504+168*j)+i)) 168)):(12 word)list`;;

let rv32_rej_samples = new_definition
 `rv32_rej_samples b j = SUB_LIST(0,256)(rv32_rej_sample(rv32_rej_stream_fields b j))`;;

let RV32_REJ_SAMPLES_APPEND_STMT =
 `!b j. rv32_rej_samples b (j+1) = APPEND (rv32_rej_samples b j)
        (SUB_LIST(0,256-LENGTH(rv32_rej_samples b j))(rv32_rej_sample(rv32_rej_refill_fields b j)))`;;

let RV32_REJ_SAMPLES_APPEND = assume_spec RV32_REJ_SAMPLES_APPEND_STMT;;

let RV32_REJ_STREAM_TERMINATES_STMT =
 `!inp:num->byte list. (!j. j<4 ==> mlkem_samplentt_terminates(inp j)) ==>
    ?k. !j. j<4 ==> LENGTH(rv32_rej_samples (inp j) k)=256`;;

let RV32_REJ_STREAM_TERMINATES = assume_spec RV32_REJ_STREAM_TERMINATES_STMT;;

let rv32_rej_refills = new_definition
 `rv32_rej_refills inp = minimal k. !j. j<4 ==> LENGTH(rv32_rej_samples (inp j) k)=256`;;

let RV32_REJ_REFILLS_STMT =
 `!inp:num->byte list. (!j. j<4 ==> mlkem_samplentt_terminates(inp j)) ==>
    (!j. j<4 ==> LENGTH(rv32_rej_samples (inp j) (rv32_rej_refills inp))=256) /\
    (!k. k<rv32_rej_refills inp ==> ?j. j<4 /\ LENGTH(rv32_rej_samples (inp j) k)<256)`;;

let RV32_REJ_REFILLS = assume_spec RV32_REJ_REFILLS_STMT;;

let RV32_REJ_STREAM_OUTPUT_STMT =
 `!r b k s:riscvstate. LENGTH(rv32_rej_samples b k)=256 /\
      read(memory :> bytes(r,512)) s = num_of_wordlist(rv32_rej_samples b k)
      ==> !i. i<256 ==> ival(read(memory :> bytes16(word_add r (word(2*i)))) s) = mlkem_sample_ntt b i`;;

let RV32_REJ_STREAM_OUTPUT = assume_spec RV32_REJ_STREAM_OUTPUT_STMT;;
