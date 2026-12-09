(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

let mldsa_signing_copy_words words =
  let at tm = subst[mk_small_numeral(4*words),`1024`;mk_small_numeral words,`256`] tm in
  let equal = prove
 (at `!d a s:riscvstate. read(memory :> bytes(d,1024)) s = read(memory :> bytes(a,1024)) s
    ==> !i. i<256 ==> read(memory :> bytes32(word_add d (word(4*i)))) s =
                       read(memory :> bytes32(word_add a (word(4*i)))) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[bytes32;READ_COMPONENT_COMPOSE;asword;through;read] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `\v:num. (v DIV 2 EXP (8*(4*i))) MOD 2 EXP (8*4)` o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_DIV;READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE(at `i<256 ==> MIN (1024-4*i) 4 = 4`)] ) in

  let copy = prove
 (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==> ?trace.
    !e d a x pc mf rb sp ra.
    aligned 4096 (word pc:int32) /\ aligned 4 mc /\ aligned 16 sp /\ aligned 4 ra /\
    ALL (nonoverlapping (d,1024)) [a,1024;ea,el;word pc,libmldsa_size]
    ==> ensures riscv
        (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) mf rb) /\
             read PC s = word(pc + plt_memcpy) /\ read RA s = ra /\ read SP s = sp /\ C_ARGUMENTS [d;a;word 1024] s /\
             (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\ (!i. i<256 ==> read(memory :> bytes32(word_add d (word(4*i)))) s = x i) /\
             read events s = APPEND (trace pc d a ra) e /\
             memaccess_inbounds (trace pc d a ra) [d,1024;a,1024;ea,el;word(pc + got_memcpy),4] [d,1024])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,1024)])`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> let th = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL) h in
    X_CHOOSE_THEN (mk_var("copy",type_of(fst(dest_exists(concl th))))) (LABEL_TAC "copy") th) THEN
  EXISTS_TAC (at `\pc d a ra. (copy:num->int32->int32->int32->int32->(32 address_uarch_event)list) pc d a (word 1024) ra`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;ALL;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`mf:num`;`rb:num`] [] THEN
  X_CHOOSE_THEN `M:num` ASSUME_TAC (EXISTS
    (at `?M. read(memory :> bytes(a,1024)) s0 = M`,at `read(memory :> bytes(a,1024)) s0`)
    (REFL(at `read(memory :> bytes(a,1024)) s0`))) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
  MLDSA_SIGNING_CALL_TAC MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_EXEC "copy"
    [`e:(32 address_uarch_event)list`;`pc:num`;`d:int32`;`a:int32`;at `word 1024:int32`;`M:num`;`ra:int32`] 1 THEN
  MP_TAC(SPECL [`d:int32`;`a:int32`;`s1:riscvstate`] equal) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC) in
  equal,copy;;

let MLDSA_SIGNING_EQUAL_POLYS,MLDSA_SIGNING_COPY_POLY_FULL  = assuming_proofs (fun () ->
  mldsa_signing_copy_words 256);;

let MLDSA_SIGNING_EQUAL_POLYVECS_44,MLDSA_SIGNING_COPY_POLYVEC_44_FULL  = assuming_proofs (fun () ->
  mldsa_signing_copy_words 1024);;
