(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let MLDSA_ETA_SEED66_STMT =
 `!s:riscvstate p. read(memory :> bytes(p,66)) s =
     read(memory :> bytes(p,64)) s +
     2 EXP 512 * (val(read(memory :> bytes8(word_add p (word 64))) s)+
       256*val(read(memory :> bytes8(word_add p (word 65))) s))`;;

let MLDSA_ETA_SEED66 = assume_spec MLDSA_ETA_SEED66_STMT;;

(* Copy the 64-byte seed into all four inputs. Each nonce is stored
   as its low byte followed by a literal zero. The x4 init returns
   immediately at this image's 0x4e00 entry. *)
let mldsa_rv32_eta_seed4 level first exit =
  let num=mk_small_numeral in let sp=`sp:int32` and pc=`pc:num` in
  let bind=vsubst[num first,`first:num`;num exit,`exit:num`] in
  let stmt=bind `!mc ea el ev. memcpy_full_contract mc ea el ev ==> !sp pc src.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
    ALL (nonoverlapping (word_add sp (word 832),384)) [word pc,libmldsa_size;ea,el;src,64] ==>
    ?delta. !e mf mr seed (N:num->byte). ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
          read PC s=word(pc+first) /\ read SP s=sp /\ read A4 s=src /\ read S8 s=src /\
          read S7 s=word_zx(N 0) /\ read S6 s=word_zx(N 1) /\ read S5 s=word_zx(N 2) /\ read S1 s=word_zx(N 3) /\
          read(memory :> bytes(src,64)) s=seed /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\ read S9 s=word_add sp (word 928) /\ read S10 s=word_add sp (word 1024) /\
          read S11 s=word_add sp (word 1120) /\
          (!j. j<4 ==> read(memory :> bytes(word_add sp (word(832+96*j)),66)) s=seed+2 EXP 512*val(N j)) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_add sp (word 832),384;src,64;word(pc + got_memcpy),4;ea,el] [word_add sp (word 832),384])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S9;S10;S11] ,, MAYCHANGE [memory :> bytes(word_add sp (word 832),384)])` in
  let exec=MLDSA_SIGNING_EXEC ("keypair_eta_seed_"^string_of_int level)(first,exit) and
    init=MLDSA_SIGNING_EXEC "keypair_eta_x4_init" (layout_range "mldsa_shake256x4_init") in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let copy n=RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` n THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int n,`:riscvstate`)) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;pc;`read A0 s`;`read A1 s`;`read A2 s`;`seed:num`;`read RA s`] (n+1) in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun ext->let th=MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL)ext in
    X_CHOOSE_THEN(mk_var("copy",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "copy") th) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    CONV_TAC flat THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;pc;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN copy 5 THEN RV32_IMAGE_STEPS_TAC exec (7--11) THEN copy 12 THEN
    RV32_IMAGE_STEPS_TAC exec (14--18) THEN copy 19 THEN RV32_IMAGE_STEPS_TAC exec (21--25) THEN copy 26 THEN
    RV32_IMAGE_STEPS_TAC exec (28--37) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake256x4_init):int32` 38 THEN
    RV32_JALR_STEP_TAC init (bind `word(pc+exit):int32`) 39 THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[MLDSA_ETA_SEED66;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[BITBLAST_RULE `word_zx(word_zx (x:byte):int32):byte=x`;DIMINDEX_8;DIMINDEX_32;LE_REFL;ARITH;VAL_WORD_0;ADD_CLAUSES;MULT_CLAUSES] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
