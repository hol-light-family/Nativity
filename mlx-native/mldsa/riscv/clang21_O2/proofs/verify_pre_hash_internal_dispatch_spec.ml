(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_return.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_common.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

let MLDSA_VERIFY_PREFIX_LENGTH_BOUND_STMT =
 `!h ctxlen phlen. mld_domain_separation_prefix_length h ctxlen phlen <= 332`;;

let MLDSA_VERIFY_PREFIX_LENGTH_BOUND = assume_spec MLDSA_VERIFY_PREFIX_LENGTH_BOUND_STMT;;

let MLDSA_VERIFY_PREHASH_INVALID_STMT =
 `!h ctxlen phlen.
    (h = 0 \/ mld_domain_separation_prefix_length h ctxlen phlen = 0) <=>
    255 < ctxlen \/ ~mld_prehash_valid h phlen`;;

let MLDSA_VERIFY_PREHASH_INVALID = assume_spec MLDSA_VERIFY_PREHASH_INVALID_STMT;;

(* On rejection the public call returns and clears the prefix. On success
   stop at verify_internal, with the complete prefix as its message and
   the five saved words needed by the wrapper's eventual epilogue. *)
let mldsa_verify_prehash_dispatch_stmt entry core sigbytes pkbytes jump_table pointer_table records =
  vsubst [mk_small_numeral entry,`start:num`;
          mk_small_numeral core,`corepc:num`;
          mk_small_numeral (entry+0x68),`resume:num`;
          mk_small_numeral sigbytes,`sigbytes:num`; mk_small_numeral pkbytes,`pkbytes:num`;
          mk_small_numeral jump_table,`jumps:num`;
          mk_small_numeral pointer_table,`pointers:num`;
          mk_small_numeral records,`records:num`]
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev
    ==> !sig ph phlen ctx ctxlen pk h pc stackpointer ra buf.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    ctxlen < 2 EXP 32 /\ phlen < 2 EXP 32 /\ h < 2 EXP 32 /\
    word_and (word_sub stackpointer (word 352)) (word 4294967264) = buf /\
    PAIRWISE nonoverlapping [buf,332; word_sub stackpointer (word 20),20;
                             word_sub buf (word 32),32] /\
    ALLPAIRS nonoverlapping [buf,332; word_sub stackpointer (word 20),20;
                             word_sub buf (word 32),32]
         [ph,phlen; ctx,ctxlen; sig,sigbytes; pk,pkbytes; word pc,libmldsa_size; ea,el]
    ==> ?delta. !e cl pl addr_randombytes r0 r1 r2 r3.
    LENGTH cl = ctxlen /\ LENGTH pl = phlen ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) addr_randombytes) /\
          read PC s = word(pc+start) /\ read SP s = stackpointer /\ read RA s = ra /\
          C_ARGUMENTS [sig;ph;word phlen;ctx;word ctxlen;pk;word h] s /\
          read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
          read (memory :> bytes(ea,el)) s = ev /\
          read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
          read (memory :> bytes(ph,phlen)) s = num_of_bytelist pl /\ read events s = e)
     (\s. (let n = mld_domain_separation_prefix_length h ctxlen phlen in
           if 255 < ctxlen \/ ~mld_prehash_valid h phlen then
             read PC s = ra /\ C_RETURN s = word 0xfffffff7 /\ read SP s = stackpointer /\
             read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
             (!i. i < 332 ==> read (memory :> bytes8(word_add buf (word i))) s = word 0)
           else
             read PC s = word(pc+corepc) /\ read RA s = word(pc+resume) /\
             read SP s = buf /\ read S0 s = stackpointer /\
             C_ARGUMENTS [sig;buf;word n;word 0;word 0;pk;word 0] s /\
             read (memory :> bytes(buf,n)) s =
               num_of_bytelist(mld_domain_separation_prefix h cl pl) /\
             read (memory :> bytes32(word_sub stackpointer (word 4))) s = ra /\
             read (memory :> bytes32(word_sub stackpointer (word 8))) s = r0 /\
             read (memory :> bytes32(word_sub stackpointer (word 12))) s = r1 /\
             read (memory :> bytes32(word_sub stackpointer (word 16))) s = r2 /\
             read (memory :> bytes32(word_sub stackpointer (word 20))) s = r3) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [buf,332; word_sub stackpointer (word 20),20;
             word_sub buf (word 32),32; ph,phlen; ctx,ctxlen; ea,el;
             word(pc + got_memset),4; word(pc + got_memcpy),4;
             word(pc+jumps),52; word(pc+pointers),48; word(pc+records),192]
            [buf,332; word_sub stackpointer (word 20),20; word_sub buf (word 32),32])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3] ,,
      MAYCHANGE [memory :> bytes(buf,332); memory :> bytes(word_sub stackpointer (word 20),20);
                 memory :> bytes(word_sub buf (word 32),32)])`;;

let mldsa_verify_prehash_init_tac exec =
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              LET_DEF; LET_END_DEF] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
      `val(mf:int32)`;`addr_randombytes:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
  RV32_IMAGE_STEPS_TAC exec (1--10) THEN MLDSA_SIGNING_BRANCH_TAC;;

let mldsa_verify_prehash_prefix_tac exec prefix =
  RV32_IMAGE_STEPS_TAC exec (11--15) THEN
  RV32_JALR_STEP_TAC exec (mldsa_verify_prehash_pc prefix) 16 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s16:riscvstate` THEN
  MLDSA_SIGNING_CALL_TAC ~simps:[LET_DEF; LET_END_DEF] exec "prefix"
    [`read events s`;`cl:byte list`;`pl:byte list`;`val(mf:int32)`;`addr_randombytes:num`] 17 THEN
  RV32_IMAGE_STEPS_TAC exec [18] THEN MLDSA_SIGNING_BRANCH_TAC;;

let MLDSA_VERIFY_PREHASH_END_TAC  = assuming_proofs (fun () ->
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let mldsa_verify_prehash_dispatch exec stmt entry prefix core prefix_full = prove
 (stmt,
  REWRITE_TAC[GSYM MLDSA_VERIFY_PREHASH_INVALID] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "copy" o MATCH_MP (SPEC_ALL prefix_full))
    (fun th -> let fill = MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
               X_CHOOSE_THEN (fst(dest_exists(concl fill))) (LABEL_TAC "fill") fill)) THEN
  MAP_EVERY X_GEN_TAC [`sig:int32`;`ph:int32`;`phlen:num`;`ctx:int32`;`ctxlen:num`;
                      `pk:int32`;`h:num`;`pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 352 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`;`buf:int32`] THEN
  let stack n = WORD_RULE(vsubst [mk_small_numeral n,`n:num`;mk_small_numeral(352-n),`m:num`]
      `word_sub (word_add sp (word 352)) (word n):int32 = word_add sp (word m)`) in
  REWRITE_TAC([PAIRWISE; ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES; WORD_ADD_0] @
              map stack [352;4;8;12;16;20]) THEN
  REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
      then SUBST1_TAC(SYM th) else failwith "prefix buffer") THEN
    MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED; ALL_TAC] THEN
  SUBGOAL_THEN `val(word h:int32) = h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `h = 0` THENL
   [mldsa_verify_prehash_init_tac exec THEN mldsa_verify_prehash_cleanup_tac exec THEN
    MLDSA_VERIFY_PREHASH_END_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word h:int32 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
  USE_THEN "copy" (MP_TAC o SPECL [`buf:int32`;`ph:int32`;`phlen:num`;`ctx:int32`;
    `ctxlen:num`;`h:num`;`pc:num`;`buf:int32`;mldsa_verify_prehash_pc (entry+0x40)]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix_events:(32 address_uarch_event)list` (LABEL_TAC "prefix")) THEN
  ASM_CASES_TAC `mld_domain_separation_prefix_length h ctxlen phlen = 0` THENL
   [mldsa_verify_prehash_init_tac exec THEN mldsa_verify_prehash_prefix_tac exec prefix THEN
    mldsa_verify_prehash_cleanup_tac exec THEN MLDSA_VERIFY_PREHASH_END_TAC;
    SUBGOAL_THEN `val(word(mld_domain_separation_prefix_length h ctxlen phlen):int32) =
                       mld_domain_separation_prefix_length h ctxlen phlen` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(SPECL [`h:num`;`ctxlen:num`;`phlen:num`] MLDSA_VERIFY_PREFIX_LENGTH_BOUND) THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(word(mld_domain_separation_prefix_length h ctxlen phlen):int32 = word 0)`
      ASSUME_TAC THENL [ASM_MESON_TAC[VAL_WORD_0]; ALL_TAC] THEN
    mldsa_verify_prehash_init_tac exec THEN mldsa_verify_prehash_prefix_tac exec prefix THEN
    RV32_IMAGE_STEPS_TAC exec (19--26) THEN
    RV32_JALR_STEP_TAC exec (mldsa_verify_prehash_pc core) 27 THEN
    MLDSA_VERIFY_PREHASH_END_TAC]);;
