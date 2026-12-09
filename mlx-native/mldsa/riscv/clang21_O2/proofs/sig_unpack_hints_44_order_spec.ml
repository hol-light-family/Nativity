(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_44_count_spec.ml";;

let MLDSA_SIG_UNPACK_HINTS_44_ORDER_TEST_STMT =
 `!pc e prev next start j (old:byte) (new:byte).
    start<j /\ j<80 ==>
    ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6dac) /\ read S4 s = word start /\ read A1 s = word j /\
           read A2 s = prev /\ read A3 s = next /\
           read(memory :> bytes8 prev) s = old /\ read(memory :> bytes8 next) s = new /\
           read events s = e)
      (\s. read PC s = word(pc+(if val old<val new then 0x6d90 else 0x6dbc)) /\
           read A4 s = word_zx new /\
           read events s = APPEND
             [EventJump(word(pc+0x6db8),word(pc+(if val old<val new then 0x6d90 else 0x6dbc)),
                        (val old<val new));
              EventLoad(prev,1);EventJump(word(pc+0x6db0),word(pc+0x6db4),F);EventLoad(next,1)] e)
      (MAYCHANGE [PC;A4;A5] ,, MAYCHANGE [events])`;;

let MLDSA_SIG_UNPACK_HINTS_44_ORDER_TEST = assume_spec MLDSA_SIG_UNPACK_HINTS_44_ORDER_TEST_STMT;;

let MLDSA_SIG_UNPACK_HINTS_44_INDEX_STORE_STMT =
 `!pc e h prev next (v:byte) j stop x.
    j<stop /\ stop<=80 /\ aligned 4 h /\ nonoverlapping (h,1024) (word pc,libmldsa_size)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x6d90) /\ read S2 s = h /\ read S3 s = word stop /\
           read A0 s = word 1 /\ read A1 s = word j /\ read A2 s = prev /\
           read A3 s = next /\ read A4 s = word_zx v /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = x i) /\
           read events s = e)
      (\s. read PC s = word(pc+(if j+1=stop then 0x6d40 else 0x6dac)) /\
           read A0 s = word 1 /\ read A1 s = word(j+1) /\
           read A2 s = word_add prev (word 1) /\ read A3 s = word_add next (word 1) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s =
                 (if i=val v then word 1 else x i)) /\
           read events s = APPEND
             [EventJump(word(pc+0x6da8),word(pc+(if j+1=stop then 0x6d40 else 0x6dac)),(j+1=stop));
              EventStore(word_add h (word(4*val v)),4)] e)
      (MAYCHANGE [PC;A1;A2;A3;A4] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes32(word_add h (word(4*val v)))])`;;

let MLDSA_SIG_UNPACK_HINTS_44_INDEX_STORE = assume_spec MLDSA_SIG_UNPACK_HINTS_44_INDEX_STORE_STMT;;
