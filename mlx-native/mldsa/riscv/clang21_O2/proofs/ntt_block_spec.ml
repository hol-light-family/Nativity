(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_inner_spec.ml";;

let rv32_mld_ntt_block_events = new_definition
 `rv32_mld_ntt_block_events (a:int32) (zt:int32) pc start len k =
   CONS (EventJump (word(pc+0x6f98),word(if start+2*len<256 then pc+0x6f30 else pc+0x6f9c),
                    (start+2*len<256)))
     (APPEND (ENUMERATEL len (rv32_mld_ntt_butterfly_events a pc start len))
             [EventLoad (word_add zt (word(4*k)),4)])`;;

let RV32_MLD_NTT_BLOCK_STMT =
 `!e a zt pc start len k (m:num->int32) z.
    aligned 4 a /\ aligned 4 zt /\ nonoverlapping (a,1024) (word(pc + load1),load1_size) /\
    0 < len /\ start + 2 * len <= 256 /\ k < 256
    ==> ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+0x6f30) /\ read T0 s = word start /\ read T1 s = word len /\
             read T2 s = word k /\ read T3 s = word(2*len) /\ read T4 s = word(8*len) /\ read T5 s = word(4*len) /\
             read T6 s = word_add a (word(4*start)) /\ read A2 s = word 256 /\ read A4 s = zt /\
             read A5 s = word 58728449 /\ read A6 s = word 4286586879 /\
             read(memory :> bytes32(word_add zt (word(4*k)))) s = z /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = m i) /\ read events s = e)
        (\s. read PC s = word(if start+2*len<256 then pc+0x6f30 else pc+0x6f9c) /\
             read T0 s = word(start+2*len) /\ read T2 s = word(k+1) /\
             read T6 s = word_add a (word(4*(start+2*len))) /\
             (!i. i < 256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_ntt_block z start len m i) /\
             read events s = APPEND (rv32_mld_ntt_block_events a zt pc start len k) e)
        (MAYCHANGE [PC; T0; T2; T6; S0; S1; S2; S3; S4; S5; S6; S7; S8] ,,
         MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let RV32_MLD_NTT_BLOCK = assume_spec RV32_MLD_NTT_BLOCK_STMT;;
