(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "riscv/proofs/base.ml";;

(* The Arm rejection proof relates a three-byte load to a pair of 12-bit
   fields. Here the memory component and addresses are those of RV32. *)

let RV32_REJ_DIMINDEX_12 = DIMINDEX_CONV `dimindex(:12)`;;
let RV32_REJ_DIMINDEX_24 = DIMINDEX_CONV `dimindex(:24)`;;

let RV32_REJ_GROUP_BYTES_STMT =
  `!buf n (l:(12 word)list) i s:riscvstate.
        read (memory :> bytes(buf,n)) s = num_of_wordlist l /\
        8 * n = 12 * LENGTH l /\ 3 * i + 3 <= n
        ==> !k. k < 3
                ==> read (memory :> bytes8(word_add buf (word(3 * i + k)))) s =
                    word_subword (word_join (EL (2 * i + 1) l) (EL (2 * i) l)
                                  :24 word) (8 * k,8)`;;

let RV32_REJ_GROUP_BYTES = assume_spec RV32_REJ_GROUP_BYTES_STMT;;

let rv32_rej_sample = define
 `rv32_rej_sample l = FILTER (\x. val x < 3329) (MAP (word_zx:12 word->int16) l)`;;

let RV32_REJ_SAMPLE_EMPTY_STMT =
 `rv32_rej_sample [] = []`;;

let RV32_REJ_SAMPLE_EMPTY = assume_spec RV32_REJ_SAMPLE_EMPTY_STMT;;

let RV32_REJ_SAMPLE_APPEND_STMT =
 `!l1 l2. rv32_rej_sample(APPEND l1 l2) =
           APPEND (rv32_rej_sample l1) (rv32_rej_sample l2)`;;

let RV32_REJ_SAMPLE_APPEND = assume_spec RV32_REJ_SAMPLE_APPEND_STMT;;

let RV32_VAL_WORD_ZX_12_16_STMT =
 `!x:12 word. val(word_zx x:int16) = val x`;;

let RV32_VAL_WORD_ZX_12_16 = assume_spec RV32_VAL_WORD_ZX_12_16_STMT;;

let RV32_REJ_SAMPLE_PAIR_STMT =
 `!v0 v1:12 word.
        rv32_rej_sample [v0; v1] =
        APPEND (if val v0 < 3329 then [word_zx v0] else [])
               (if val v1 < 3329 then [word_zx v1] else [])`;;

let RV32_REJ_SAMPLE_PAIR = assume_spec RV32_REJ_SAMPLE_PAIR_STMT;;

let RV32_READ_BYTES16_APPEND_STMT =
 `!(a:int32) (l1:int16 list) (l2:int16 list) s:riscvstate.
     read (memory :> bytes(a,2 * LENGTH l1)) s = num_of_wordlist l1 /\
     read (memory :> bytes(word_add a (word(2 * LENGTH l1)),2 * LENGTH l2)) s =
     num_of_wordlist l2
     ==> read (memory :> bytes(a,2 * LENGTH(APPEND l1 l2))) s =
         num_of_wordlist(APPEND l1 l2)`;;

let RV32_READ_BYTES16_APPEND = assume_spec RV32_READ_BYTES16_APPEND_STMT;;

let RV32_READ_BYTES16_CONS_STMT =
 `!(a:int32) x (l:int16 list) s:riscvstate.
     read (memory :> bytes16 a) s = x /\
     read (memory :> bytes(word_add a (word 2),2 * LENGTH l)) s =
     num_of_wordlist l
     ==> read (memory :> bytes(a,2 * LENGTH(CONS x l))) s =
         num_of_wordlist(CONS x l)`;;

let RV32_READ_BYTES16_CONS = assume_spec RV32_READ_BYTES16_CONS_STMT;;

let RV32_READ_BYTES16_NIL_STMT =
 `!(a:int32) s:riscvstate.
     read (memory :> bytes(a,2 * LENGTH([]:int16 list))) s =
     num_of_wordlist([]:int16 list)`;;

let RV32_READ_BYTES16_NIL = assume_spec RV32_READ_BYTES16_NIL_STMT;;

let RV32_SUB_LIST_APPEND_RIGHT_STMT =
 `!l1 l2:A list n.
        LENGTH l1 <= n
        ==> SUB_LIST(0,n) (APPEND l1 l2) =
            APPEND l1 (SUB_LIST(0,n - LENGTH l1) l2)`;;

let RV32_SUB_LIST_APPEND_RIGHT = prove
 (RV32_SUB_LIST_APPEND_RIGHT_STMT,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LENGTH; SUB_0] THEN
  X_GEN_TAC `l2:A list` THEN INDUCT_TAC THEN
  REWRITE_TAC[LE; NOT_SUC; LE_SUC; SUB_LIST_CLAUSES; SUB_SUC; CONS_11] THEN
  ASM_SIMP_TAC[]);;

let RV32_SUB_LIST_REJ_SAMPLE_PREFIX_STMT =
 `!(l:(12 word)list) k m.
        m <= LENGTH(rv32_rej_sample(SUB_LIST(0,k) l)) \/ LENGTH l <= k
        ==> SUB_LIST(0,m) (rv32_rej_sample l) =
            SUB_LIST(0,m) (rv32_rej_sample(SUB_LIST(0,k) l))`;;

let RV32_SUB_LIST_REJ_SAMPLE_PREFIX = assume_spec RV32_SUB_LIST_REJ_SAMPLE_PREFIX_STMT;;

let rv32_rej_prefix = new_definition
 `rv32_rej_prefix xs i = rv32_rej_sample(SUB_LIST(0,2*i) xs)`;;

let rv32_rej_piece = new_definition
 `rv32_rej_piece n lo hi = SUB_LIST(0,256-n) (rv32_rej_sample[lo;hi])`;;

let RV32_REJ_PREFIX_0_STMT =
 `!xs. rv32_rej_prefix xs 0 = []`;;

let RV32_REJ_PREFIX_0 = assume_spec RV32_REJ_PREFIX_0_STMT;;

let RV32_REJ_PREFIX_STEP_STMT =
 `!xs:(12 word)list. !i. 2*(i+1) <= LENGTH xs ==>
    rv32_rej_prefix xs (i+1) =
      APPEND (rv32_rej_prefix xs i) (rv32_rej_sample[EL (2*i) xs;EL (2*i+1) xs])`;;

let RV32_REJ_PREFIX_STEP = assume_spec RV32_REJ_PREFIX_STEP_STMT;;

let RV32_REJ_PREFIX_CAPPED_STEP_STMT =
 `!xs:(12 word)list. !off i. 2*(i+1)<=LENGTH xs /\ off+LENGTH(rv32_rej_prefix xs i)<256 ==>
    SUB_LIST(0,256-off)(rv32_rej_prefix xs (i+1)) = APPEND (rv32_rej_prefix xs i)
        (rv32_rej_piece (off+LENGTH(rv32_rej_prefix xs i)) (EL (2*i) xs) (EL (2*i+1) xs))`;;

let RV32_REJ_PREFIX_CAPPED_STEP = assume_spec RV32_REJ_PREFIX_CAPPED_STEP_STMT;;

let RV32_REJ_PIECE_CASES_STMT =
 `!n lo hi. n<256 ==>
    rv32_rej_piece n lo hi =
      APPEND (if val lo<3329 then [word_zx lo] else [])
             (if (if val lo<3329 then n+1 else n)<256 /\ val hi<3329 then [word_zx hi] else [])`;;

let RV32_REJ_PIECE_CASES = assume_spec RV32_REJ_PIECE_CASES_STMT;;

let RV32_REJ_PIECE_LEN_STMT =
 `!n lo hi. n<256 ==>
     n+LENGTH(rv32_rej_piece n lo hi) =
       (let m = if val lo<3329 then n+1 else n in
        if m<256 /\ val hi<3329 then m+1 else m)`;;

let RV32_REJ_PIECE_LEN = assume_spec RV32_REJ_PIECE_LEN_STMT;;

let RV32_REJ_PIECE_BYTES_STMT =
 `!r n lo hi (s:riscvstate). n<256 /\
     (val(lo:12 word)<3329 ==> read(memory :> bytes16(word_add r (word(2*n)))) s = word_zx lo) /\
     ((if val lo<3329 then n+1 else n)<256 /\ val(hi:12 word)<3329 ==>
        read(memory :> bytes16(word_add r (word(2*(if val lo<3329 then n+1 else n))))) s = word_zx hi)
     ==> read(memory :> bytes(word_add r (word(2*n)),2*LENGTH(rv32_rej_piece n lo hi))) s =
         num_of_wordlist(rv32_rej_piece n lo hi)`;;

let RV32_REJ_PIECE_BYTES = assume_spec RV32_REJ_PIECE_BYTES_STMT;;
