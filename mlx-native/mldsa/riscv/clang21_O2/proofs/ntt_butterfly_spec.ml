(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_montgomery_spec.ml";;

needs "lib/riscv/steps.ml";;

let RV32_MLDSA_NTT_EXEC = MLDSA_SIGNING_EXEC "mldsa_poly_ntt" (layout_range "mldsa_poly_ntt");;

let RV32_MLD_NTT_BUTTERFLY_STMT =
 `!e p delta j stop x y (z:int32) pc.
     let q = word_add p delta in
     aligned 4 p /\ aligned 4 q /\ j < stop /\ stop <= 256 /\
     nonoverlapping (p,4) (q,4) /\
     ALLPAIRS nonoverlapping [p,4; q,4] [word(pc + load1),load1_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+0x6f48) /\ read S2 s = p /\ read T5 s = delta /\
            read S3 s = word j /\ read S1 s = word stop /\ read S0 s = z /\
            read A5 s = word 58728449 /\
            read A6 s = word 4286586879 /\
            read (memory :> bytes32 p) s = x /\ read (memory :> bytes32 q) s = y /\
            read events s = e)
       (\s. read PC s = word(if j + 1 < stop then pc+0x6f48 else pc+0x6f8c) /\
            read S2 s = word_add p (word 4) /\ read S3 s = word(j + 1) /\
            read (memory :> bytes32 p) s = word_add x (mld_fqmul y z) /\
            read (memory :> bytes32 q) s = word_sub x (mld_fqmul y z) /\
            read events s = APPEND
              [EventJump (word(pc+0x6f88),word(if j + 1 < stop then pc+0x6f48 else pc+0x6f8c),(j+1<stop));
               EventStore (p,4); EventStore (q,4); EventLoad (p,4); EventLoad (q,4)] e)
       (MAYCHANGE [PC; S2; S3; S4; S5; S6; S7; S8] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes32 p; memory :> bytes32 q])`;;

let RV32_MLD_NTT_BUTTERFLY = assume_spec RV32_MLD_NTT_BUTTERFLY_STMT;;
