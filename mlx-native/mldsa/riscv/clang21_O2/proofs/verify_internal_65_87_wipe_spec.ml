(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Each triple gives the JALR address, destination offset from SP and
   number of bytes cleared. S2 holds a scratch pointer; S1 holds status. *)
let mldsa_verify_internal_wipe entry finish calls =
  let num = mk_small_numeral in
  let ranges = mk_list(map (fun (_,off,len) -> mk_pair(num off,num len)) calls,
                       `:num#num`) in
  let _,last_off,last_len = last calls in
  let at = vsubst [num entry,`entry:num`; num finish,`finish:num`;
                   num (last_off + last_len - 32),`span:num`;
                   ranges,`ranges:(num#num)list`] in
  let exec = MLDSA_SIGNING_EXEC ("verify_internal_wipe_" ^ string_of_int entry)
               (entry,finish) in
  let rec fills start first = function
    | [] -> ALL_TAC
    | (site,off,len)::rest ->
      let jump = first + (site - start) / 4 in
      let state = mk_var("s" ^ string_of_int(jump+1),`:riscvstate`) in
      RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN
      RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` jump THEN
      MLDSA_SIGNING_CALL_TAC exec "fill"
        [`read events s`;`pc:num`;`read A0 s`;`word 0:int32`;
         mk_comb(`word:num->int32`,num len);`read RA s`] (jump+1) THEN
      SUBGOAL_THEN (vsubst [num off,`off:num`;num len,`len:num`;state,`s:riscvstate`]
        `read(memory :> bytes(word_add sp (word off),len)) s = 0`) ASSUME_TAC THENL
       [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      fills (site+4) (jump+2) rest in
  prove(at
   `!mf ea el ev. memset_full_contract mf ea el ev ==>
      !pc sp. aligned 4096 (word pc:int32) /\ aligned 4 mf /\ aligned 16 sp /\
      nonoverlapping (word_add sp (word 32),span) (ea,el) /\
      nonoverlapping (word_add sp (word 32),span) (word pc,libmldsa_size)
      ==> ?delta. !e status mc mr.
      ensures riscv
       (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
              (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read S1 s = status /\
            read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+finish) /\ read S1 s = status /\
            ALL (\(off,n). read(memory :> bytes(word_add sp (word off),n)) s = 0) ranges /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_add sp (word 32),span;ea,el;word(pc + got_memset),4]
                                     [word_add sp (word 32),span])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S2] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 32),span)])`,
   REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
     let fill = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
     X_CHOOSE_THEN (fst(dest_exists(concl fill))) (LABEL_TAC "fill") fill) THEN
   REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
   META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
   ENSURES_INIT_TAC "s0" THEN
   FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
   SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
     ASSUME_TAC THENL
    [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
   fills entry 1 calls THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
   CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

(* The two 48-byte challenge buffers at level 65 start 64 bytes apart. *)
let MLDSA_VERIFY_INTERNAL_65_WIPE  = assuming_proofs (fun () ->
  mldsa_verify_internal_wipe 0xf948 0xfa90
    [(0xf95c,0x0020,1024); (0xf974,0x0420,1024); (0xf998,0x0820,30720);
     (0xf9c0,0x8020,1024); (0xf9ec,0x8420,5120); (0xfa14,0x9820,48);
     (0xfa3c,0x9860,48);   (0xfa64,0x98a0,64);   (0xfa8c,0x98e0,768)]);;

let MLDSA_VERIFY_INTERNAL_87_WIPE  = assuming_proofs (fun () ->
  mldsa_verify_internal_wipe 0x14254 0x14398
    [(0x14268,0x0020,1024); (0x14280,0x0420,1024); (0x142a0,0x0820,57344);
     (0x142c8,0xe820,1024); (0x142f4,0xec20,7168); (0x1431c,0x10820,64);
     (0x14344,0x10860,64);  (0x1436c,0x108a0,64);  (0x14394,0x108e0,1024)]);;
