(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_decision_spec.ml";;

let mldsa_pk_from_sk_check_t0 entry head off len cmp mask =
  let n=mk_small_numeral and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_check_t0_"^string_of_int entry) (entry,head+52) in
  let at=vsubst[n entry,`entry:num`;n(head+52),`stop:num`;n head,`head:num`;n off,`off:num`;n len,`len:num`] in
  let q=at `word_add sk (word off):int32` and t=(head-entry)/4 in
  let st i=mk_var("s"^string_of_int i,`:riscvstate`) in
  let read r i=list_mk_icomb "read"[r;st i] and ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] in
  prove(at `!e pc sk p x y. ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(pc+entry) /\ read S2 s=sk /\ read S7 s=p /\
          (!i. i<len ==> read(memory :> bytes8(word_add p (word i))) s=x i) /\
          (!i. i<len ==> read(memory :> bytes8(word_add (word_add sk (word off)) (word i))) s=y i) /\ read events s=e)
     (\s. read PC s=word(pc+stop) /\
          (word_zx(word_xor (read S2 s) (read S5 s)):byte)=mld_ct_memcmp x y len /\
          read events s=APPEND (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p (word_add sk (word off)) pc)) e /\
          memaccess_inbounds (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p (word_add sk (word off)) pc)) [p,len;word_add sk (word off),len] [])
     (MAYCHANGE [PC;S2;S5;S7;A0;A1;A2;A3;A4] ,, MAYCHANGE [events])`,
    REPEAT GEN_TAC THEN REWRITE_TAC ar THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--t) THEN
    MP_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) (REWRITE_RULE ar (SPECL[`e:(32 address_uarch_event)list`;`pc:num`;`p:int32`;q;`x:num->byte`;`y:num->byte`] cmp))) THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int(t+1)) THEN
    MP_TAC(SPECL[read `events:(riscvstate,(32 address_uarch_event)list)component` (t+1);`pc:num`;read `S5` (t+1);at `mldsa_verify_diff x y len`] mask) THEN
    RISCV_BIGSTEP_TAC exec ("s"^string_of_int(t+2)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MLDSA_PK_FROM_SK_DIFF_MASK]);;
