(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/invntt_layout.ml";;

let RV32_INVNTT_SUM = BITBLAST_RULE
 `word_ishr (word_shl (word_add (word_sx y) (word_sx x)) 16) 16:int32 =
  word_sx (word_add (x:int16) (y:int16))`;;

let RV32_INVNTT_DIFF = BITBLAST_RULE
 `word_ishr (word_shl (word_sub (word_sx y) (word_sx x)) 16) 16:int32 =
  word_sx (word_sub (y:int16) (x:int16))`;;

let RV32_INVNTT_NARROW_SUM = BITBLAST_RULE
 `word_zx(word_add t (word_add (word_sx y) (word_sx x)):int32):int16 =
  word_zx(word_add (word_sx (word_add (x:int16) (y:int16))) t:int32)`;;

let RV32_INVNTT_BARRED = REWRITE_RULE
 [WORD_RULE `word_add (word 33554432) (word_mul y (word 20159)):int32 =
             word_add (word_mul y (word 20159)) (word 33554432)`] BARRED_SCALAR;;

let rv32_invntt_butterfly_stmt segment =
 (vsubst [segment,`segment:byte list`] `!e p delta j stop x y (z:int16) pc.
     let q = word_add p delta in
     aligned 2 p /\ aligned 2 q /\ j < stop /\ stop <= 256 /\
     nonoverlapping (p,2) (q,2) /\
     ALLPAIRS nonoverlapping [p,2; q,2] [word(pc+load1),load1_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
            read PC s = word(pc+mlkem_poly_invntt_tomont_butterfly) /\ read S4 s = p /\ read T5 s = delta /\
            read S5 s = word j /\ read S2 s = word stop /\ read S1 s = word_sx z /\
            read S3 s = word_mul (word_sx z) (word 0xf3010000) /\
            read A1 s = word 4294963967 /\ read T1 s = word 4294963967 /\
            read A6 s = word 33554432 /\ read T0 s = word 20159 /\
            read (memory :> bytes16 p) s = x /\ read (memory :> bytes16 q) s = y /\
            read events s = e)
       (\s. read PC s = word(if j + 1 < stop then pc+mlkem_poly_invntt_tomont_butterfly else pc+mlkem_poly_invntt_tomont_block_next) /\
            read S4 s = word_add p (word 2) /\ read S5 s = word(j + 1) /\
            read (memory :> bytes16 p) s = barred(word_add x y) /\
            read (memory :> bytes16 q) s = invntt_fqmul_c z (word_sub y x) /\
            read events s = APPEND
              [EventJump (word(pc+mlkem_poly_invntt_tomont_butterfly_branch),word(if j + 1 < stop then pc+mlkem_poly_invntt_tomont_butterfly else pc+mlkem_poly_invntt_tomont_block_next),(j+1<stop));
               EventStore (q,2); EventLoad (q,2); EventStore (p,2); EventLoad (p,2); EventLoad (q,2)] e)
       (MAYCHANGE [PC; S4; S5; S6; S7; S8; S9] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes16 p; memory :> bytes16 q])`);;

let RV32_INVNTT_BUTTERFLY_RULE exec stmt = prove
 (stmt,
 REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN
 ABBREV_TAC `q = word_add p delta:int32` THEN RV32_IMAGE_STEPS_TAC exec (4--26) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; RV32_INVNTT_SUM; RV32_INVNTT_DIFF; RV32_INVNTT_NARROW_SUM;
   RV32_INVNTT_BARRED; RV32_MONT_PRODUCT; invntt_fqmul_c] THEN
 REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
 ASM_SIMP_TAC[MOD_LT; ARITH_RULE `stop <= 256 ==> stop < 2 EXP 32`;
   ARITH_RULE `j < stop /\ stop <= 256 ==> j + 1 < 2 EXP 32`] THEN
 COND_CASES_TAC THEN REWRITE_TAC[]);;
