(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/invntt_montgomery_spec.ml";;

needs "lib/riscv/steps.ml";;

let RV32_MLDSA_INVNTT_EXEC = MLDSA_SIGNING_EXEC "mldsa_poly_invntt_tomont"
  (layout_range "mldsa_poly_invntt_tomont");;

let RV32_MLD_INVNTT_BUTTERFLY_STMT =
 `!e p delta j stop x y (z:int32) pc.
     let q = word_add p delta in
     aligned 4 p /\ aligned 4 q /\ j < stop /\ stop <= 256 /\
     nonoverlapping (p,4) (q,4) /\
     ALLPAIRS nonoverlapping [p,4; q,4] [word(pc + load1),load1_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+0x705c) /\ read S1 s = p /\ read T4 s = delta /\
            read S2 s = word j /\ read T6 s = word stop /\ read S0 s = z /\
            read A3 s = word 58728449 /\ read A1 s = word 4294967295 /\
            read A2 s = word 4286586879 /\
            read (memory :> bytes32 p) s = x /\ read (memory :> bytes32 q) s = y /\
            read events s = e)
       (\s. read PC s = word(if j + 1 < stop then pc+0x705c else pc+0x70c0) /\
            read S1 s = word_add p (word 4) /\ read S2 s = word(j + 1) /\
            read (memory :> bytes32 p) s = word_add x y /\
            read (memory :> bytes32 q) s = mld_fqmul (word_sub x y) z /\
            read events s = APPEND
              [EventJump (word(pc+0x70bc),word(if j + 1 < stop then pc+0x705c else pc+0x70c0),(j+1<stop));
               EventStore (q,4); EventLoad (q,4); EventStore (p,4); EventLoad (p,4); EventLoad (q,4)] e)
       (MAYCHANGE [PC; S1; S2; S3; S4; S5; S6; S7; S8; S9] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes32 p; memory :> bytes32 q])`;;

let RV32_MLD_INVNTT_BUTTERFLY = assume_spec RV32_MLD_INVNTT_BUTTERFLY_STMT;;
