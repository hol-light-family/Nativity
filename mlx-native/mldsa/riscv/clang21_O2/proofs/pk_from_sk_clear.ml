(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_clear_44_spec.ml";;

(* The local frame holds packed t0, one scratch polynomial, decoded s1,
   a 32-byte temporary, both hash buffers and rho. *)
let mldsa_pk_from_sk_clear level k l entry calls ret =
  let num=mk_small_numeral and s=`s:riscvstate` in
  let count=8 in
  let js=0--(count-1) in
  let f j=mk_comb(`saved:num->int32`,num j) in
  let regs=map(fun j->mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`))js in
  let saved=map(fun j->vsubst[num(2024-4*j),`o':num`;f j,`v:int32`] `read(memory :> bytes32(word_add restore (word o'))) s=v`)js in
  let restored=map2(fun r j->mk_eq(list_mk_icomb "read" [r;s],f j))regs js in
  let tmp=32+416*k in
  let sh=tmp+1024 in
  let key=sh+1024*l in
  let regions=[32,416*k;tmp,1024;sh,1024*l;key+32,64;key+96,64] in
  let len=key+192-32 in
  let zeroes=map(fun(o',n)->vsubst[num o',`o':num`;num n,`n:num`] `read(memory :> bytes(word_add work (word o'),n)) (s:riscvstate)=0`)regions in
  let bind=vsubst[num entry,`entry:num`;num len,`len:num`;num(2028-4*count),`first:num`;num(4*count+4),`savedlen:num`;
    mk_list(`SP`::regs,`:(riscvstate,int32)component`),`clobber:((riscvstate,int32)component)list`;
    num(key+28),`anchor:num`;
    mk_abs(s,list_mk_conj saved),`saved_in:riscvstate->bool`;mk_abs(s,list_mk_conj(restored@zeroes)),`done:riscvstate->bool`] in
  let body=bind `aligned 4 (word pc:int32) /\ aligned 4 mf /\ aligned 4 ra /\ aligned 16 work /\ aligned 4 restore /\
    ALL (nonoverlapping (word_add work (word 32),len)) [word_add restore (word first),savedlen;word pc,libmldsa_size;ea,el] ==>
    ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s=word(pc+entry) /\ read SP s=work /\ read S0 s=word_add restore (word 2032) /\ read S1 s=status /\ read S6 s=word_add work (word anchor) /\
          read(memory :> bytes32(word(pc + got_memset))) s=(mf:int32) /\ read(memory :> bytes(ea,el)) s=ev /\
          read(memory :> bytes32(word_add restore (word 2028))) s=ra /\ saved_in s /\ read events s=e)
     (\s. read PC s=ra /\ C_RETURN s=status /\ read SP s=word_add restore (word 2032) /\ read RA s=ra /\ done s /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_add work (word 32),len;word_add restore (word first),savedlen;
            ea,el;word(pc + got_memset),4] [word_add work (word 32),len])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (clobber:((riscvstate,int32)component)list) ,,
      MAYCHANGE [memory :> bytes(word_add work (word 32),len)])` in
  let pre,run=dest_imp body in
  let xs=[`pc:num`;`work:int32`;`restore:int32`;`ra:int32`] in
  let stmt=list_mk_forall([`mf:int32`;`ea:int32`;`el:num`;`ev:num`],mk_imp(`memset_full_contract mf ea el ev`,
    list_mk_forall(xs,mk_imp(pre,mk_exists(`delta:(32 address_uarch_event)list`,list_mk_forall([`e:(32 address_uarch_event)list`;`status:int32`;`saved:num->int32`],run)))))) in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open pk_from_sk erasure" in
  let name="pk_from_sk_clear_" in
  let exec=MLDSA_SIGNING_EXEC (name^string_of_int level) (entry,ret+4) in
  let rec wipe j first sites=match sites with []->RV32_IMAGE_STEPS_TAC exec (first--((ret-entry)/4+1+j)) | site::tail->
    let jump=(site-entry)/4+1+j and offset,size=el j regions in
    MLDSA_SIGN44_ZERO_CALL_TAC exec first jump offset size THEN wipe(j+1)(jump+2)tail in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun th->let rule=MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
    X_CHOOSE_THEN(fst(dest_exists(concl rule))) (LABEL_TAC "fill") rule) THEN MAP_EVERY X_GEN_TAC xs THEN
    REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN wipe 0 1 calls THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
