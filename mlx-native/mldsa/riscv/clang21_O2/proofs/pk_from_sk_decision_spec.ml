(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_PK_FROM_SK_DIFF_MASK_STMT =
 `!x y n. mld_ct_memcmp x y n =
    (if mldsa_verify_diff x y n=word 0 then word 0 else word 255)`;;

let MLDSA_PK_FROM_SK_DIFF_MASK = assume_spec MLDSA_PK_FROM_SK_DIFF_MASK_STMT;;

(* The XOR accumulator in S5 passes through the mask and cancels at
   the final validation branch. Only the low byte is consumed. *)
let mldsa_pk_from_sk_t0_mask entry =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_t0_mask_"^string_of_int entry) (entry,entry+20) in
  prove(vsubst[n entry,`entry:num`;n(entry+20),`stop:num`]
    `!e pc u (d:byte). ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s=word(pc+entry) /\ read S5 s=u /\ read A0 s=word_zx d /\ read events s=e)
      (\s. read PC s=word(pc+stop) /\ word_zx(word_xor (read S2 s) (read S5 s)):byte =
              (if d=word 0 then word 0 else word 255) /\ read events s=e)
      (MAYCHANGE [PC;A0;A1;S2])`,
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `n<1 <=> n=0`;VAL_EQ_0] THEN BITBLAST_TAC);;

let mldsa_pk_from_sk_decision entry valid =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_decision_"^string_of_int entry) (entry,entry+48) in
  let at=vsubst[n entry,`entry:num`;n(entry+44),`br:num`;n(entry+48),`fall:num`;n valid,`yes:num`] in
  prove(at `!e pc u m n1 n2 r d ok.
     (ok <=> (word_zx(word_xor r m):byte=word 0) /\ (word_zx(word_or n1 n2):byte=word 0) /\ d=word 0) ==>
     ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(pc+entry) /\ read A0 s=u /\ read A1 s=word_zx (d:byte) /\
          read S2 s=r /\ read S5 s=m /\ read S3 s=n1 /\ read S4 s=n2 /\ read events s=e)
     (\s. read PC s=word(if ok then pc+yes else pc+fall) /\
          read events s=CONS (EventJump(word(pc+br),word(if ok then pc+yes else pc+fall),ok)) e)
     (MAYCHANGE [PC;A0;A1;A2;A3;A4] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--12) THEN
    FIRST_ASSUM(fun th->
      let guard,_=dest_cond(rhs(concl(check(fun h->lhs(concl h)=`read PC s12`) th))) in
      SUBGOAL_THEN (mk_eq(guard,`ok:bool`)) (fun eq->RULE_ASSUM_TAC(REWRITE_RULE[eq])) THENL
       [FIRST_ASSUM(fun h->if is_iff(concl h) && lhs(concl h)=`ok:bool` then REWRITE_TAC[h] else failwith "validity") THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[ARITH_RULE `n<1 <=> n=0`;VAL_EQ_0] THEN BITBLAST_TAC;ALL_TAC]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
