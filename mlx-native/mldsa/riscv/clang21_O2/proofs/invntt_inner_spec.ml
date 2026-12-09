(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_butterfly_spec.ml";;

let rv32_mld_invntt_butterfly_events = new_definition
 `rv32_mld_invntt_butterfly_events (a:int32) pc start len j =
    let p = word_add a (word(4 * (start + j))) and q = word_add a (word(4 * (start + len + j))) in
    [EventJump (word(pc+0x70bc),word(if j+1<len then pc+0x705c else pc+0x70c0),(j+1<len));
     EventStore (q,4); EventLoad (q,4); EventStore (p,4); EventLoad (p,4); EventLoad (q,4)]`;;

needs "lib/riscv/ntt_loop.ml";;

let RV32_MLD_INVNTT_PAIR_ADDRESS = WORD_RULE
  `word_add (word_add a (word(4*(start+j)))) (word(4*len)):int32 =
   word_add a (word(4*(start+len+j)))`;;

let RV32_MLD_INVNTT_INNER_STMT =
 `!e a pc start len (m:num->int32) z.
    aligned 4 a /\ nonoverlapping (a,1024) (word(pc + load1),load1_size) /\
    0 < len /\ start + 2 * len <= 256
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+0x705c) /\ read S1 s = word_add a (word(4 * start)) /\
             read T4 s = word(4 * len) /\ read S2 s = word start /\ read T6 s = word(start+len) /\
             read S0 s = z /\ read A3 s = word 58728449 /\ read A1 s = word 4294967295 /\
             read A2 s = word 4286586879 /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(pc+0x70c0) /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_invntt_block z start len m i) /\
             read events s = APPEND (ENUMERATEL len (rv32_mld_invntt_butterfly_events a pc start len)) e)
        (MAYCHANGE [PC; S1; S2; S3; S4; S5; S6; S7; S8; S9] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let RV32_MLD_INVNTT_INNER = assume_spec RV32_MLD_INVNTT_INNER_STMT;;
