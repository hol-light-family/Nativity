(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_buffer_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sampling.ml";;

let mldsa_rv32_eta_words = new_definition
 `mldsa_rv32_eta_words eta off b i =
    SUB_LIST(0,256-off) (mld_rej_eta_list eta b i)`;;

let MLDSA_ETA_WORDS_STEP_STMT =
 `!eta off b i. off<=256 ==>
    let ws=mldsa_rv32_eta_words eta off b i in
    let t=mld_rej_eta_nibble b i in
    mldsa_rv32_eta_words eta off b (i+1) =
      if mld_rej_eta_valid eta t /\ off+LENGTH ws<256
      then APPEND ws [mld_rej_eta_coeff eta t] else ws`;;

let MLDSA_ETA_WORDS_STEP = assume_spec MLDSA_ETA_WORDS_STEP_STMT;;

let MLDSA_ETA_WORDS_LENGTH_STMT =
 `!eta off b i. LENGTH(mldsa_rv32_eta_words eta off b i)=MIN (256-off) (LENGTH(mld_rej_eta_list eta b i))`;;

let MLDSA_ETA_WORDS_LENGTH = assume_spec MLDSA_ETA_WORDS_LENGTH_STMT;;

let MLDSA_ETA_BUFFER_APPEND  = assuming_proofs (fun () ->
  let value32=CONV_RULE (DEPTH_CONV NUM_DIV_CONV) (REWRITE_RULE[GSYM BYTES32_WBYTES;DIMINDEX_32]
    (INST_TYPE [`:32`,`:N`] VAL_READ_WBYTES)) in
  prove
  (`!s:riscvstate a off (ws:int32 list) keep v.
     read(memory :> bytes(word_add a (word(4*off)),4*LENGTH ws)) s=num_of_wordlist ws /\
     (keep ==> read(memory :> bytes32(word_add a (word(4*(off+LENGTH ws))))) s=v) ==>
     let next=if keep then APPEND ws [v] else ws in
     read(memory :> bytes(word_add a (word(4*off)),4*LENGTH next)) s=num_of_wordlist next`,
   REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   REWRITE_TAC[LENGTH_APPEND;LENGTH;ARITH_RULE `4*(n+SUC 0)=4*n+4`;NUM_OF_WORDLIST_APPEND;NUM_OF_WORDLIST_SING;DIMINDEX_32;
               READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE;GSYM value32;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM LEFT_ADD_DISTRIB] THEN
   ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;ARITH_RULE `8*(4*n)=32*n`;num_of_wordlist;MULT_CLAUSES;ADD_CLAUSES]));;

let MLDSA_ETA_BUFFER_BYTE_STMT =
 `!s:riscvstate src len B b i.
    read(memory :> bytes(src,len)) s=B /\ mldsa_rv32_buffer_byte B=b /\ i<len ==>
    read(memory :> bytes8(word_add src (word i))) s=b i`;;

let MLDSA_ETA_BUFFER_BYTE = assume_spec MLDSA_ETA_BUFFER_BYTE_STMT;;

(* Extend the already written prefix by the low nibble and then by the
   high nibble. The prefix can reach 256 between the two stores. *)
let MLDSA_ETA_BUFFER_STEP_STMT =
 `!s:riscvstate a eta off b i.
    let ws=mldsa_rv32_eta_words eta off b (2*i) in
    let n=off+LENGTH ws in
    let low=mld_rej_eta_nibble b (2*i) in let top=mld_rej_eta_nibble b (2*i+1) in
    let lo=mld_rej_eta_valid eta low in let hi=mld_rej_eta_valid eta top in
    let k=if lo then n+1 else n in
    n<256 /\
    read(memory :> bytes(word_add a (word(4*off)),4*LENGTH ws)) s=num_of_wordlist ws /\
    (lo ==> read(memory :> bytes32(word_add a (word(4*n)))) s=mld_rej_eta_coeff eta low) /\
    (hi /\ k<256 ==> read(memory :> bytes32(word_add a (word(4*k)))) s=mld_rej_eta_coeff eta top)
    ==> let next=mldsa_rv32_eta_words eta off b (2*(i+1)) in
        off+LENGTH next=(if hi /\ k<256 then k+1 else k) /\
        read(memory :> bytes(word_add a (word(4*off)),4*LENGTH next)) s=num_of_wordlist next`;;

let MLDSA_ETA_BUFFER_STEP = assume_spec MLDSA_ETA_BUFFER_STEP_STMT;;

(* Project the two branch decisions and the counter from the finite list
   of acceptance bits specified by mld_rej_eta_declass. *)
let mldsa_rv32_eta_count = new_definition
 `mldsa_rv32_eta_count off D i =
    off+MIN (256-off) (LENGTH(FILTER (\x. x) (SUB_LIST(0,2*i) D)))`;;

let MLDSA_ETA_PASS_DECISIONS_STMT =
 `!eta off b len g D. mld_rej_eta_bytes eta 256 off b len=g /\ mld_rej_eta_declass eta 256 off b len=D ==>
   LENGTH D=2*g /\
   (!i. i<=g ==> mldsa_rv32_eta_count off D i=off+LENGTH(mldsa_rv32_eta_words eta off b (2*i))) /\
   (!i. i<g ==> (EL (2*i) D <=> mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i))) /\
                (EL (2*i+1) D <=> mld_rej_eta_valid eta (mld_rej_eta_nibble b (2*i+1))))`;;

let MLDSA_ETA_PASS_DECISIONS = assume_spec MLDSA_ETA_PASS_DECISIONS_STMT;;

let MLDSA_ETA_COUNTER_FROM_BITS_STMT =
 `!eta off b len D. mld_rej_eta_declass eta 256 off b len=D ==>
      mld_rej_eta_ctr eta 256 off b len=mldsa_rv32_eta_count off D (LENGTH D DIV 2)`;;

let MLDSA_ETA_COUNTER_FROM_BITS = assume_spec MLDSA_ETA_COUNTER_FROM_BITS_STMT;;

let MLDSA_ETA_COUNTER_BOUND_STMT =
 `!off D i. off<=256 ==> mldsa_rv32_eta_count off D i<=256 /\
    val(word(mldsa_rv32_eta_count off D i):int32)=mldsa_rv32_eta_count off D i`;;

let MLDSA_ETA_COUNTER_BOUND = assume_spec MLDSA_ETA_COUNTER_BOUND_STMT;;
