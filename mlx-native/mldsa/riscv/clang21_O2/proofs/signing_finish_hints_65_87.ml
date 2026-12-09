(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_call_65_87_spec.ml";;
needs "mldsa/model/mldsa_native_hints.ml";;

let mldsa_sign_wide_finish_hints k clen cap size coff low high tmp entry ret sigbytes begin_pack pack reset =
  let n=mk_small_numeral in
  let status=if k=6 then `S7` else `S6` in
  let at=vsubst[n k,`k:num`;n clen,`clen:num`;n cap,`cap:num`;n size,`size:num`;n coff,`coff:num`;
    n low,`low:num`;n high,`high:num`;n tmp,`tmp:num`;n entry,`entry:num`;n ret,`ret:num`;n(ret+4),`next:num`;
    n sigbytes,`sigbytes:num`;n(256*k),`coeffs:num`;n(128*k),`highbytes:num`;n(cap+k),`hintbytes:num`;
    n(sigbytes-cap-k),`hstart:num`;status,`status:(riscvstate,int32)component`] in
  let statement=at `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !pc sp sig x B. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
      PAIRWISE nonoverlapping [sig,sigbytes;sp,size;word_sub sp (word 64),64] /\
      ALLPAIRS nonoverlapping [sig,sigbytes;sp,size;word_sub sp (word 64),64] [word pc,libmldsa_size;ea,el] ==>
   ?delta. !e c rb. ensures riscv
    (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) rb) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sig /\
         read(memory :> bytes(word_add sp (word coff),clen)) s=c /\
         (!i. i<coeffs ==> read(memory :> bytes32(word_add (word_add sp (word low)) (word(4*i)))) s=x i) /\
         (!j. j<highbytes ==> read(memory :> bytes8(word_add (word_add sp (word high)) (word j))) s=B j) /\
         read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
    (\s. read PC s=word(pc+next) /\ read status s=mld_pack_hints_ret cap k (mld_polyvec_make_hint_32 x B) /\
         read(memory :> bytes(sig,clen)) s=c /\
         (mld_hint_count (mld_polyvec_make_hint_32 x B) coeffs<=cap ==>
          !j. j<hintbytes ==> read(memory :> bytes8(word_add (word_add sig (word hstart)) (word j))) s=
                       mld_pack_hints cap k (mld_polyvec_make_hint_32 x B) j) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
          [sig,sigbytes;sp,size;word_sub sp (word 64),64;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
          [sig,sigbytes;word_add sp (word tmp),1024;word_sub sp (word 64),64])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [status] ,,
     MAYCHANGE [memory :> bytes(sig,clen);memory :> bytes(word_add sig (word hstart),hintbytes);
                memory :> bytes(word_add sp (word tmp),1024);memory :> bytes(word_sub sp (word 64),64)])` in
  let exec=MLDSA_SIGNING_EXEC ("sign_hint_finish_"^string_of_int k) (entry,entry+4) in
  let choose label=X_CHOOSE_THEN (mk_var(label,`:(32 address_uarch_event)list`)) (LABEL_TAC label) in
  let layout=ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let call label k args=let s=mk_var("s"^string_of_int(k-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN label (MP_TAC o SPECL(vsubst[s,`s:riscvstate`] `read events s`::args)) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int k) in
  prove(statement,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "copy") (LABEL_TAC "fill")) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  USE_THEN "copy" (fun h->MP_TAC(SPECL [`sig:int32`;`sp:int32`;`pc:num`]
     (MATCH_MP (SPEC_ALL begin_pack) h))) THEN
  ANTS_TAC THENL [layout;DISCH_THEN(choose "start")] THEN
  USE_THEN "fill" (fun h->MP_TAC(SPECL [`sig:int32`;at `word_add sp (word low):int32`;at `word_add sp (word high):int32`;
     at `word_add sp (word tmp):int32`;`x:num->int32`;`B:num->byte`;`pc:num`;`sp:int32`;at `word(pc+ret):int32`]
    (MATCH_MP (SPEC_ALL pack) h))) THEN
  ANTS_TAC THENL [layout;DISCH_THEN(choose "hints")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`rb:num`] [] THEN
  call "start" 1 [`c:num`;`val(mf:int32)`;`rb:num`] THEN
  call "hints" 2 [`val(mc:int32)`;`rb:num`] THEN
  MP_TAC(SPECL [`pc:num`;`read events s2`;at `mld_pack_hints_ret cap k (mld_polyvec_make_hint_32 x B)`] reset) THEN
  ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s3" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
