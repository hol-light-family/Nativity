(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/check_pk_compare_spec.ml";;
needs "mlkem/riscv/clang21_O2/enc_derand_k2.ml";;
needs "mlkem/riscv/clang21_O2/enc_derand_k3.ml";;
needs "mlkem/riscv/clang21_O2/enc_derand_k4.ml";;

(* The compare loop accumulates both the OR and the XOR of the byte
   differences. The two registers saved across the wipes are equal exactly
   when the low byte of the OR is zero, for any value of the XOR. *)

let enc_derand_exec level mc =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    mc (layout_range ("mlkem" ^ string_of_int level ^ "_enc_derand"));;

let ENC_DERAND_K2_EXEC = enc_derand_exec 512
  rv32im_mlkem_multilevel_O2_mlkem512_enc_derand_mc;;
let ENC_DERAND_K3_EXEC = enc_derand_exec 768
  rv32im_mlkem_multilevel_O2_mlkem768_enc_derand_mc;;
let ENC_DERAND_K4_EXEC = enc_derand_exec 1024
  rv32im_mlkem_multilevel_O2_mlkem1024_enc_derand_mc;;

let ENC_DERAND_COMPARE_RULE exec first =
  let at offset = mk_small_numeral (first + offset) in
  let entry = at 0 and branch = at 28 and finish = at 32 and next = at 56 in
  let inst = vsubst [entry,`entry:num`; branch,`branch:num`;
                     finish,`finish:num`; next,`next:num`] in
  prove
   (inst `!e pk buf k n m pc.
       0 < k /\ k < 2 EXP 32 ==>
       ensures riscv
         (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
              read PC s = word(pc + entry) /\ read A3 s = pk /\ read S5 s = buf /\
              read A1 s = word 0 /\ read A2 s = word_add buf (word k) /\
              read (memory :> bytes(pk,k)) s = n /\ read (memory :> bytes(buf,k)) s = m /\
              read events s = e)
         (\s. read PC s = word(pc + next) /\ (read S6 s = read S5 s <=> n = m) /\
              read events s = APPEND
                (ENUMERATEL k (checkpk_compare_events pk buf (pc+entry) (pc+branch) (pc+finish) k)) e /\
              memaccess_inbounds
                (ENUMERATEL k (checkpk_compare_events pk buf (pc+entry) (pc+branch) (pc+finish) k))
                [pk,k; buf,k] [])
         (MAYCHANGE [PC; A0; A1; A3; A4; A5; S5; S6] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `k:num` (inst `pc + entry:num`) (inst `pc + finish:num`)
     (inst `\i s. read A3 s = word_add pk (word i) /\ read S5 s = word_add buf (word i) /\
                 read A2 s = word_add buf (word k) /\
                 read (memory :> bytes(pk,k)) s = n /\ read (memory :> bytes(buf,k)) s = m /\
                 (word_and (read A1 s) (word 255) = word 0 <=>
                  n MOD 2 EXP (8 * i) = m MOD 2 EXP (8 * i)) /\
                 read events s = APPEND (ENUMERATEL i
                   (checkpk_compare_events pk buf (pc+entry) (pc+branch) (pc+finish) k)) e`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[WORD_ADD_0; WORD_AND_0; MULT_CLAUSES; EXP; MOD_1; ENUMERATEL; APPEND] THEN
      SUBSUMED_ID_MAYCHANGE_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN GHOST_INTRO_TAC `q:int32` `read A1` THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun (a,v) ->
        MP_TAC(SPECL [a;`k:num`;v;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC) [`pk:int32`,`n:num`; `buf:int32`,`m:num`] THEN
      RV32_IMAGE_STEPS_TAC exec (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CHECKPK_BRANCH] THEN
      REPEAT CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[];
        CONV_TAC WORD_RULE; CONV_TAC WORD_RULE;
        ASM_REWRITE_TAC[ONCE_REWRITE_RULE[WORD_OR_SYM] CHECKPK_OR_BYTE; CHECKPK_MOD_STEP] THEN
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[MOD_MOD_REFL; EQ_SYM_EQ];
        REWRITE_TAC[ENUMERATEL_ADD1; GSYM APPEND_ASSOC; checkpk_compare_events; APPEND] THEN
        COND_CASES_TAC THEN REWRITE_TAC[]];
      GHOST_INTRO_TAC `q:int32` `read A1` THEN GHOST_INTRO_TAC `x:int32` `read A0` THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `n < 2 EXP (8*k) /\ m < 2 EXP (8*k)` STRIP_ASSUME_TAC THENL
       [MAP_EVERY (fun tm -> UNDISCH_THEN tm (SUBST1_TAC o SYM))
          [`read(memory :> bytes(pk,k)) s0 = n`; `read(memory :> bytes(buf,k)) s0 = m`] THEN
        REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--6) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[CHECKPK_COMPARE_INBOUNDS; LE_REFL] THEN
      SUBGOAL_THEN `(n:num) = m <=> word_and q (word 255):int32 = word 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_iff o concl) o check (fun th -> free_in `q:int32` (concl th))) THEN
        ASM_SIMP_TAC[MOD_LT] THEN MESON_TAC[];
        POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC]]);;

let ENC_DERAND_K2_COMPARE = assuming_proofs (fun () -> ENC_DERAND_COMPARE_RULE ENC_DERAND_K2_EXEC 0x97e8);;
let ENC_DERAND_K3_COMPARE = assuming_proofs (fun () -> ENC_DERAND_COMPARE_RULE ENC_DERAND_K3_EXEC 0xcb30);;
let ENC_DERAND_K4_COMPARE = assuming_proofs (fun () -> ENC_DERAND_COMPARE_RULE ENC_DERAND_K4_EXEC 0x4524);;
