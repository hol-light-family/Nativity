(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "mlkem/lib/mlkem_native_ntt.ml";;
needs "mlkem/riscv/lib/montgomery.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/layout.ml";;

install_layout (layout_labels ["mlkem_poly_ntt",
 ["layer_setup",0x48; "block",0x64; "butterfly",0x80;
  "butterfly_branch",0xbc; "block_next",0xc0; "block_branch",0xcc;
  "layer_next",0xd0; "layer_branch",0xd4; "restore",0xd8;
  "return",0xfc]]);;

let RV32_NTT_STORES = prove
 (`(!x:int16 t:int32. word_zx(word_add (word_sx x) t):int16 = word_add x (word_zx t)) /\
   (!x:int16 t:int32. word_zx(word_sub (word_sx x) t):int16 = word_sub x (word_zx t))`,
  CONJ_TAC THEN BITBLAST_TAC);;

let rv32_ntt_butterfly_stmt segment =
 (vsubst[segment,`segment:byte list`] `!e p delta j stop x y (z:int16) pc.
     let q = word_add p delta in
     aligned 2 p /\ aligned 2 q /\ j < stop /\ stop <= 256 /\
     nonoverlapping (p,2) (q,2) /\
     ALLPAIRS nonoverlapping [p,2; q,2] [word(pc+load1),load1_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) (segment:byte list) /\
            read PC s = word(pc+mlkem_poly_ntt_butterfly) /\ read S2 s = p /\ read T3 s = delta /\
            read S3 s = word j /\ read S0 s = word stop /\ read T6 s = word_sx z /\
            read S1 s = word_mul (word_sx z) (word 0xf3010000) /\
            read A6 s = word 4294963967 /\
            read (memory :> bytes16 p) s = x /\ read (memory :> bytes16 q) s = y /\
            read events s = e)
       (\s. read PC s = word(if j + 1 < stop then pc+mlkem_poly_ntt_butterfly else pc+mlkem_poly_ntt_block_next) /\
            read S2 s = word_add p (word 2) /\ read S3 s = word(j + 1) /\
            read (memory :> bytes16 p) s = word_add x (ntt_fqmul_c z y) /\
            read (memory :> bytes16 q) s = word_sub x (ntt_fqmul_c z y) /\
            read events s = APPEND
              [EventJump (word(pc+mlkem_poly_ntt_butterfly_branch),word(if j + 1 < stop then pc+mlkem_poly_ntt_butterfly else pc+mlkem_poly_ntt_block_next),(j+1<stop));
               EventStore (p,2); EventStore (q,2); EventLoad (p,2); EventLoad (q,2)] e)
       (MAYCHANGE [PC; S2; S3; S4; S5; S6; S7] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes16 p; memory :> bytes16 q])`);;

let RV32_NTT_BUTTERFLY_RULE exec stmt = prove
 (stmt,
 REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
 STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--12) THEN
 ABBREV_TAC `q = word_add p delta:int32` THEN RV32_IMAGE_STEPS_TAC exec (13--16) THEN
 ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND; RV32_NTT_STORES; RV32_MONT_PRODUCT; ntt_fqmul_c] THEN
 REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
 ASM_SIMP_TAC[MOD_LT; ARITH_RULE `stop <= 256 ==> stop < 2 EXP 32`;
   ARITH_RULE `j < stop /\ stop <= 256 ==> j + 1 < 2 EXP 32`] THEN
 COND_CASES_TAC THEN REWRITE_TAC[]);;
