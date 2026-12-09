(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

let mldsa_rv32_buffer_byte = new_definition
 `mldsa_rv32_buffer_byte B j = word((B DIV 2 EXP (8*j)) MOD 256):byte`;;

let MLDSA_UNIFORM_BUFFER_BYTES_STMT =
 `!s:riscvstate src len B b i.
    read(memory :> bytes(src,len)) s = B /\ mldsa_rv32_buffer_byte B = b /\ 3*i+2<len ==>
    read(memory :> bytes8(word_add src (word(3*i)))) s = b(3*i) /\
    read(memory :> bytes8(word_add (word_add src (word(3*i))) (word 1))) s = b(3*i+1) /\
    read(memory :> bytes8(word_add (word_add src (word(3*i))) (word 2))) s = b(3*i+2)`;;

let MLDSA_UNIFORM_BUFFER_BYTES = assume_spec MLDSA_UNIFORM_BUFFER_BYTES_STMT;;

let MLDSA_UNIFORM_BUFFER_EXTEND  = assuming_proofs (fun () ->
  let value32 = CONV_RULE (DEPTH_CONV NUM_DIV_CONV) (REWRITE_RULE[GSYM BYTES32_WBYTES;DIMINDEX_32]
    (INST_TYPE [`:32`,`:N`] VAL_READ_WBYTES)) in
  prove
 (`!s:riscvstate a (b:num->byte) i.
    let l = mld_rej_uniform_list b i in
    read(memory :> bytes(a,4*LENGTH l)) s = num_of_wordlist l /\
    (val(mld_rej_uniform_cand b i)<8380417 ==>
     read(memory :> bytes32(word_add a (word(4*LENGTH l)))) s = mld_rej_uniform_cand b i)
    ==> read(memory :> bytes(a,4*LENGTH(mld_rej_uniform_list b (i+1)))) s =
          num_of_wordlist(mld_rej_uniform_list b (i+1))`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;MLD_REJ_UNIFORM_LIST_SUC] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND_NIL;LENGTH_APPEND;LENGTH;NUM_OF_WORDLIST_APPEND;NUM_OF_WORDLIST_SING;
    DIMINDEX_32;ARITH_RULE `4*(n+SUC 0)=4*n+4`] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE;GSYM value32] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*(4*n)=32*n`;num_of_wordlist;MULT_CLAUSES;ADD_CLAUSES]));;

let MLDSA_UNIFORM_COUNTER_STEP_STMT =
 `!b i. LENGTH(mld_rej_uniform_list b (i+1)) =
      if val(mld_rej_uniform_cand b i)<8380417 then LENGTH(mld_rej_uniform_list b i)+1
      else LENGTH(mld_rej_uniform_list b i)`;;

let MLDSA_UNIFORM_COUNTER_STEP = assume_spec MLDSA_UNIFORM_COUNTER_STEP_STMT;;

let MLDSA_UNIFORM_LAST_COUNTER_STMT =
 `!b len g. mld_rej_uniform_groups 256 0 b len=g ==>
   LENGTH(mld_rej_uniform_list b g) = mld_rej_uniform_ctr 256 0 b len`;;

let MLDSA_UNIFORM_LAST_COUNTER = assume_spec MLDSA_UNIFORM_LAST_COUNTER_STMT;;

let MLDSA_UNIFORM_APPEND_COUNTER_STMT =
 `!b len off g. off<256 /\ mld_rej_uniform_groups 256 off b len=g ==>
   off+LENGTH(mld_rej_uniform_list b g) = mld_rej_uniform_ctr 256 off b len`;;

let MLDSA_UNIFORM_APPEND_COUNTER = assume_spec MLDSA_UNIFORM_APPEND_COUNTER_STMT;;
