(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_chknorm_image_spec.ml";;

let mldsa_signing_norm_gate name entry call branch target bound setup after extra saved =
  let num = mk_small_numeral and exec = MLDSA_SIGNING_EXEC name (entry,branch+4) in
  let inst = [num entry,`entry:num`;num call,`call:num`;num branch,`branch:num`;
              num (call+4),`ret:num`;num (branch+4),`next:num`;num target,`target:num`;
              num bound,`bound:num`;setup,`setup:int32->int32->riscvstate->bool`;
              after,`after:riscvstate->bool`;extra,`extra:int32->(int32#num)list`;
              mk_list([`PC`;`RA`;`A0`;`A1`;`A2`;`A3`;`A4`;`A5`;`A6`;`A7`]@saved,`:(riscvstate,int32)component`),`clobbers:((riscvstate,int32)component)list`] in
  let at tm = rhs(concl(DEPTH_CONV BETA_CONV(vsubst inst tm))) in
  let j = (call-entry)/4+1 and stop = (branch-entry)/4+2 in
  prove(at
   `?trace. !e pc sp a x mc mf mr.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 a
     ==> ensures riscv
       (\s. ALL (\(addr,bs). bytes_loaded s addr bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ setup sp a s /\
            (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s = e)
       (\s. let bad = ~(mld_poly_chknorm x (word bound) = word 0) in
            read PC s = word(if bad then pc+target else pc+next) /\ after s /\
            read events s = APPEND (trace pc sp a bad) e /\
            memaccess_inbounds (trace pc sp a bad) (CONS (a,1024) (extra sp)) [])
       (MAYCHANGE (clobbers:((riscvstate,int32)component)list) ,, MAYCHANGE [events])`,
   X_CHOOSE_THEN `f:int32->num->int32->(32 address_uarch_event)list` (LABEL_TAC "norm")
     MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
   EXISTS_TAC (at `\pc (sp:int32) a bad.
     CONS (EventJump(word(pc+branch),word(if bad then pc+target else pc+next),bad))
       (APPEND ((f:int32->num->int32->(32 address_uarch_event)list) a pc (word(pc+ret)))
          (CONS (EventJump(word(pc+call),word(pc + mldsa_poly_chknorm),T))
                (MAP (\(p,n). EventLoad(p,n)) (extra sp))))`) THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;MAP] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
     ASSUME_TAC THENL
    [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
   RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
   RV32_IMAGE_STEPS_TAC exec (1--(j-1)) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_poly_chknorm):int32` j THEN
   RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int j,`:riscvstate`)) THEN
   MLDSA_SIGNING_CALL_TAC exec "norm"
    [`read events s`;`a:int32`;at `word bound:int32`;`x:num->int32`;`pc:num`;at `word(pc+ret):int32`;
     `mc:num`;`mf:num`;`mr:num`] (j+1) THEN
   RV32_IMAGE_STEPS_TAC exec ((j+2)--stop) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;
