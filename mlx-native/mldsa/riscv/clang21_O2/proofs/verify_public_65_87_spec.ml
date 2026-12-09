(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

let mldsa_verify_pure_prefix = new_definition
 `mldsa_verify_pure_prefix (ctx:byte list) =
    CONS (word 0) (CONS (word(LENGTH ctx)) ctx)`;;

(* mldsa_verify_pure_prefix is the prefix of the pure verify of the AArch64
   and x86 statements, mld_domain_separation_prefix 0. *)
let MLDSA_VERIFY_PURE_PREFIX_DOMAIN_SEPARATION = prove
 (`!ctx. mldsa_verify_pure_prefix ctx = mld_domain_separation_prefix 0 ctx []`,
  REWRITE_TAC[mldsa_verify_pure_prefix; mld_domain_separation_prefix]);;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg ctx key sg (m:byte list) (context:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH m<2 EXP 32 /\ LENGTH context<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 0xb250),0xb250))
        [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;msg,LENGTH m;ctx,LENGTH context]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH context);pk] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH context)) s = num_of_bytelist context /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s =
             (if 255<LENGTH context then word 0xfffffff7
              else if mldsa_verify65_ok sg key
                (mldsa_verify65_mu (word 0) key (mldsa_verify_pure_prefix context) m 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0xb250),0xb250;pk,1952;sig,3309;msg,LENGTH m;ctx,LENGTH context;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0xb250),0xb250])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb250),0xb250)])`;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg ctx key sg (m:byte list) (context:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH m<2 EXP 32 /\ LENGTH context<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 0x12350),0x12350))
        [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;msg,LENGTH m;ctx,LENGTH context]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH context);pk] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH context)) s = num_of_bytelist context /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s =
             (if 255<LENGTH context then word 0xfffffff7
              else if mldsa_verify87_ok sg key
                (mldsa_verify87_mu (word 0) key (mldsa_verify_pure_prefix context) m 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x12350),0x12350;pk,2592;sig,4627;msg,LENGTH m;ctx,LENGTH context;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x12350),0x12350])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x12350),0x12350)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_api.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "spec/fips204/fips204.ml";;

let mldsa_verify_pure_fips204_statement correct status =
  let imports,body = strip_forall correct in
  let contracts,body = dest_imp body in
  let args,body = strip_forall body in
  let layout,execution = dest_imp body in
  let return = find_term
    (fun t -> is_eq t && fst(strip_comb(lhs t)) = `C_RETURN:riscvstate->int32`)
    execution in
  list_mk_forall(imports,mk_imp(contracts,
    list_mk_forall(args,mk_imp(layout,subst [status,rhs return] execution))));;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_verify_pure_fips204_statement MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    `word_zx (mld_verify_status
      (mldsa_verify mldsa65 (list_of_seq key 1952) m (list_of_seq sg 3309) context)):int32`;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_verify_pure_fips204_statement MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    `word_zx (mld_verify_status
      (mldsa_verify mldsa87 (list_of_seq key 2592) m (list_of_seq sg 4627) context)):int32`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

let MLDSA_VERIFY_PURE_PREFIX_STMT =
 `!s:riscvstate a ctx.
    read(memory :> bytes8(a:int32)) s = word 0 /\
    read(memory :> bytes8(word_add a (word 1))) s = word(LENGTH ctx) /\
    read(memory :> bytes(word_add a (word 2),LENGTH ctx)) s = num_of_bytelist ctx
    ==> read(memory :> bytes(a,2+LENGTH ctx)) s = num_of_bytelist(mldsa_verify_pure_prefix ctx)`;;

let MLDSA_VERIFY_PURE_PREFIX = assume_spec MLDSA_VERIFY_PURE_PREFIX_STMT;;

(* Both entries share the instruction sequence and the 384-byte
   local allocation. Down-alignment can use another 16 bytes. *)
let mldsa_verify_public_full stmt name entry core_depth core_entry core =
 let frame = core_depth + 400 in
 let word_pc offset =
   vsubst [mk_small_numeral (entry + offset),`offset:num`] `word(pc+offset):int32` in
 let at n offset tm =
   vsubst [mk_small_numeral n,`n:num`;mk_small_numeral offset,`offset:num`] tm in
 let core = MLD_FIPS204_DISCHARGE core in
 prove
 (stmt,
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+0xe0) in
  let core_target =
    vsubst [mk_small_numeral core_entry,`offset:num`] `word(pc+offset):int32` in
  let regs = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] in
  let import = [`ea:int32`;`el:num`;`ev:num`] in
  let contracts = ASSUME `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let images i =
    let state = mk_var("s" ^ string_of_int i,`:riscvstate`) in
    SUBGOAL_THEN (vsubst[state,`s:riscvstate`]
      `ALL (\(a,b). bytes_loaded s a b)
         (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
      ASSUME_TAC THENL
       [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] in
  let witness n th =
    X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let prefix_len = prove
   (`!ctx:byte list. LENGTH(mldsa_verify_pure_prefix ctx)=2+LENGTH ctx`,
    REWRITE_TAC[mldsa_verify_pure_prefix;LENGTH] THEN ARITH_TAC) in
  let pick n th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;prefix_len] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
       ((ASM_ARITH_TAC THEN NO_TAC) ORELSE (ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN(witness n)] in
  let bot_offset th =
    let tm = `word_sub (word_add bottom (word p)) (word q):int32 = word_add bottom (word d)` in
    let p,q = th in
    BITBLAST_RULE (vsubst [mk_small_numeral p,`p:num`;mk_small_numeral q,`q:num`;mk_small_numeral(p-q),`d:num`] tm) in
  let empty_bytes = prove
   (`!a s:riscvstate. read(memory :> bytes(a:int32,0)) s = 0`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL]) in
  let norm = [GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_ASSOC;WORD_ADD_0;
              ARITH_RULE `n+2=2+n`] in
  let unaligned_sp = core_depth + 16 in
  let stack_cases =
    at core_depth unaligned_sp
      `!bottom:int32. aligned 16 bottom ==>
         word_and (word_add bottom (word offset)) (word 4294967264) =
           word_add bottom (word n) \/
         word_and (word_add bottom (word offset)) (word 4294967264) =
           word_add bottom (word offset)` in
  let mask_cases =
    at core_depth unaligned_sp
      `word_and bottom (word 15):int32 = word 0 ==>
       word_and (word_add bottom (word offset)) (word 4294967264) =
         word_add bottom (word n) \/
       word_and (word_add bottom (word offset)) (word 4294967264) =
         word_add bottom (word offset)` in
  let setup_sp = prove
   (stack_cases,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(BITBLAST_RULE mask_cases) THEN
    UNDISCH_TAC `aligned 16 (bottom:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN MP_TAC(ISPECL [`bottom:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]) in
  let run off valid empty =
    let stack_at off =
      vsubst[mk_small_numeral off,`off:num`] `word_add bottom (word off):int32` in
    let wsp = stack_at off in
    let const = [bot_offset(frame,frame);bot_offset(frame,384);bot_offset(off,core_depth);
      BITBLAST_RULE (at frame unaligned_sp
        `word_add (word_add bottom (word n)) (word 4294966912):int32 =
           word_add bottom (word offset)`)] in
    let frame_norm th = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE(const @ norm) th) in
    let call_fill = MATCH_MP (SPECL (`mf:int32`::import) MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)
      (CONJUNCT2 contracts) in
    SUBGOAL_THEN (list_mk_comb(`aligned:num->int32->bool`,[`16`;wsp])) ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    witness "wipe" call_fill THEN
    (if valid then
       pick "core" (frame_norm(SPECL [`pc:num`;wsp;word_pc 0x98;`pk:int32`;`sig:int32`;
         `msg:int32`;wsp;`word 0:int32`;`key:num->byte`;`sg:num->byte`;
         `mldsa_verify_pure_prefix context`;`m:byte list`;`0`;`mr:int32`]
         (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ import)
           core) contracts)))
     else ALL_TAC) THEN
    (if valid && not empty then
       witness "copy" (MATCH_MP (SPECL (`mc:int32`::import) MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL)
         (CONJUNCT1 contracts))
     else ALL_TAC) THEN
    META_EXISTS_TAC THEN GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    let steps a b = RV32_IMAGE_STEPS_TAC exec (a--b) in
    let regs_norm = RULE_ASSUM_TAC(REWRITE_RULE(const @ norm)) in
    steps 1 1 THEN regs_norm THEN steps 2 12 THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `val(word(LENGTH(context:byte list)):int32)=LENGTH context` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT];ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[word_ule;relational2]) THEN MLDSA_SIGNING_BRANCH_TAC THEN
    (if valid then
       steps 13 15 THEN
       SUBGOAL_THEN `(word(LENGTH(context:byte list)):int32=word 0 <=> LENGTH context=0)` ASSUME_TAC THENL
        [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
       MLDSA_SIGNING_BRANCH_TAC THEN
       (if empty then ALL_TAC
        else steps 16 25 THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memcpy):int32` 26 THEN
             images 26 THEN
             FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
             MLDSA_SIGNING_CALL_TAC ~simps:[ASSUME `val(word(LENGTH(context:byte list)):int32)=LENGTH context`] exec "copy"
               [`read events s`; `pc:num`;stack_at (off+2);
                `ctx:int32`;`word(LENGTH(context:byte list)):int32`;`num_of_bytelist(context:byte list)`;
                word_pc 0x70] 27 THEN
             steps 28 32) THEN
       let j = if empty then 16 else 33 in
       steps j (j+3) THEN RV32_JALR_STEP_TAC exec core_target (j+4) THEN
       images (j+4) THEN regs_norm THEN
       let st = mk_var("s" ^ string_of_int(j+4),`:riscvstate`) in
       SUBGOAL_THEN (vsubst[st,`s:riscvstate`;wsp,`a:int32`]
          `read(memory :> bytes(a,2+LENGTH context)) s = num_of_bytelist(mldsa_verify_pure_prefix context)`)
           (fun th -> ASSUME_TAC(if empty then REWRITE_RULE
             [ASSUME `LENGTH(context:byte list)=0`;ADD_CLAUSES] th else th)) THENL
          [MATCH_MP_TAC MLDSA_VERIFY_PURE_PREFIX THEN
           REWRITE_TAC norm THEN CONV_TAC NUM_REDUCE_CONV THEN
           ASM_REWRITE_TAC[WORD_ZX_0;empty_bytes] THEN
           (if empty then
              SUBGOAL_THEN `context:byte list=[]` ASSUME_TAC THENL
               [ASM_MESON_TAC[LENGTH_EQ_NIL];ASM_REWRITE_TAC[num_of_bytelist;WORD_ZX_0]]
            else ASM_REWRITE_TAC[] THEN
              ASM_SIMP_TAC[WORD_ZX_WORD;DIMINDEX_8;DIMINDEX_32;ARITH;
                           MOD_LT; ARITH_RULE `~(255<n) ==> n<256`]);
           ALL_TAC] THEN
       REMOVE_THEN "core" (MP_TAC o SPEC (list_mk_icomb "read" [`events`;st])) THEN
       ASM_REWRITE_TAC([prefix_len;ADD_CLAUSES;ARITH_RULE `n+2=2+n`;
         C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] @ norm) THEN
       RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+5)) THEN
       steps (j+6) (j+6)
     else steps 13 14) THEN
    let i = if not valid then 15 else (if empty then 23 else 40) in
    steps i (i+4) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` (i+5) THEN images(i+5) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "wipe"
      [`read events s`;`pc:num`;wsp;`word 0:int32`;`word 332:int32`;word_pc 0xb4] (i+6) THEN
    steps (i+7) (i+8) THEN regs_norm THEN steps (i+9) (i+17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC( [GSYM APPEND_ASSOC;APPEND] @ const @ norm) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN TRY(DISCHARGE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC frame THEN
  X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES;bot_offset(frame,frame);WORD_ADD_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `bottom:int32` setup_sp) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   map (fun off -> ASM_CASES_TAC `255<LENGTH(context:byte list)` THENL
     [run off false false;
      ASM_CASES_TAC `LENGTH(context:byte list)=0` THENL [run off true true;run off true false]])
    [core_depth;unaligned_sp]);;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_65_87_fips204_model_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_VERIFY65_PURE_FIPS204_STMT =
 `!sg key m context.
    (word_zx (mld_verify_status
      (mldsa_verify mldsa65 (list_of_seq key 1952) m (list_of_seq sg 3309) context)):int32) =
      if 255<LENGTH context then word 0xfffffff7
      else if mldsa_verify65_ok sg key
        (mldsa_verify65_mu (word 0) key (mldsa_verify_pure_prefix context) m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY65_PURE_FIPS204 = assume_spec MLDSA_VERIFY65_PURE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_VERIFY87_PURE_FIPS204_STMT =
 `!sg key m context.
    (word_zx (mld_verify_status
      (mldsa_verify mldsa87 (list_of_seq key 2592) m (list_of_seq sg 4627) context)):int32) =
      if 255<LENGTH context then word 0xfffffff7
      else if mldsa_verify87_ok sg key
        (mldsa_verify87_mu (word 0) key (mldsa_verify_pure_prefix context) m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY87_PURE_FIPS204 = assume_spec MLDSA_VERIFY87_PURE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigl ml ctxl pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 3309 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 1952 /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          ALL (nonoverlapping (word_sub stackpointer (word 45648),45648))
              [(sig,3309); (m,mlen); (ctx,ctxlen); (pk,1952);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_verify) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,3309)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,1952)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (mldsa_verify mldsa65 pkl ml sigl ctxl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 45648),45648)])`;;

let MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigl ml ctxl pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 4627 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 2592 /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          ALL (nonoverlapping (word_sub stackpointer (word 74576),74576))
              [(sig,4627); (m,mlen); (ctx,ctxlen); (pk,2592);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,4627)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,2592)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (mldsa_verify mldsa87 pkl ml sigl ctxl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74576),74576)])`;;

let MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
