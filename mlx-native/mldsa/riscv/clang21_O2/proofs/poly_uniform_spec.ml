(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_scalar_initial_shake_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_scalar_rejection_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

let MLDSA_UNIFORM_SCALAR_LOCAL_SP_STMT =
 `!base:int32. aligned 16 base ==>
   word_and (word_add base (word 336)) (word 4294967264)=word_add base (word 336) \/
   word_and (word_add base (word 336)) (word 4294967264)=word_add base (word 320)`;;

let MLDSA_UNIFORM_SCALAR_LOCAL_SP = assume_spec MLDSA_UNIFORM_SCALAR_LOCAL_SP_STMT;;

let MLDSA_NATIVE_POLY_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let a=`a:int32` and seed=`seed:int32` and m=`M:num` and pc=`pc:num` in
  let exec=MLDSA_SIGNING_EXEC "mldsa_poly_uniform" (layout_range "mldsa_poly_uniform") in
  let num=mk_small_numeral in let addr n=if n=0 then `base:int32` else vsubst[num n,`n:num`] `word_add base (word n):int32` in
  let sub n d=WORD_RULE(vsubst[addr n,`p:int32`;num d,`d:num`;addr(n-d),`q:int32`] `word_sub p (word d):int32=q`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;WORD_SUB_0;ADD_CLAUSES;MULT_CLAUSES] in
  let norm n=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[sub n 320;sub n 16;KECCAK_READ_STATE;
              mldsa_uniform_scalar_layout;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  let w lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let prep n lab th=MP_TAC(norm n th) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(w lab)] in
  let st i=mk_var("s"^string_of_int i,`:riscvstate`) in
  let big n lab args i=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st(i-1)) THEN
    REMOVE_THEN lab (MP_TAC o norm n o SPECL(mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,st(i-1))::args)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int i) in
  let path n=
    SUBGOAL_THEN(mk_comb(`aligned 16:int32->bool`,addr n)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    USE_THEN "initial" (prep n "stream" o SPECL[addr n;seed;pc]) THEN
    prep n "reject" (SPECL[addr n;pc;a;m] MLDSA_UNIFORM_SCALAR_REJECTION) THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports (map(fun j->parse_term("S"^string_of_int j)) (0--9)) THEN
    SUBGOAL_THEN `M<2 EXP 272` ASSUME_TAC THENL
     [UNDISCH_TAC `read(memory :> bytes(seed,34)) s0=M` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE;GSYM(ARITH_RULE `8*34=272`);READ_BYTES_BOUND];ALL_TAC] THEN
    FIRST_ASSUM(fun th->if concl th=`M<2 EXP 272` then ASSUME_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) th) else failwith "seed") THEN
    RV32_IMAGE_STEPS_TAC exec (1--16) THEN big n "stream" [m;`mc:int32`;`mr:int32`] 17 THEN
    big n "reject" imports 18 THEN
    RV32_IMAGE_STEPS_TAC exec [19;20] THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_shake128_release):int32` 21 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(ar@[sub n 16]) exec "release"
     [`read events s`;addr(n+16);pc;`mc:int32`;`mr:int32`;addr n;`read RA s`] 22 THEN
    RV32_IMAGE_STEPS_TAC exec (23--27) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 28 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st 28) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;pc;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] 29 THEN
    RV32_IMAGE_STEPS_TAC exec (30--43) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove
   (`!mf ea el ev. memset_full_contract mf ea el ev ==>
    !a seed M pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 a /\
     mld_rej_uniform_terminates(mld_shake128_stream 34 M) /\
     nonoverlapping (word_sub stackpointer (word 1456),1456) (a,1024) /\
     nonoverlapping (word_sub stackpointer (word 1456),1456) (seed,34) /\
     ALLPAIRS nonoverlapping [word_sub stackpointer (word 1456),1456;a,1024] [word pc,libmldsa_size;ea,el] ==>
     ?delta. !e mc mr. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(mr:int32))) /\
           read PC s=word(pc + mldsa_poly_uniform) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [a;seed] s /\
           read(memory :> bytes(seed,34)) s=M /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=ra /\ read(memory :> bytes(a,1024)) s=num_of_wordlist(list_of_seq(mld_poly_uniform M) 256) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta
               [seed,34;word_sub stackpointer (word 1456),1456;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
               [word_sub stackpointer (word 1456),1456;a,1024])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1456),1456);memory :> bytes(a,1024)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun ext->
      LABEL_TAC "initial" (MATCH_MP(SPEC_ALL MLDSA_UNIFORM_SCALAR_INITIAL_SHAKE) ext) THEN
      w "release" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_SHAKE128_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext) THEN
      w "fill" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext)) THEN
    MAP_EVERY X_GEN_TAC [a;seed;m;pc] THEN WORD_FORALL_OFFSET_TAC 1456 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC(ar@[sub 1456 1456;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC(MATCH_MP(SPEC `base:int32` MLDSA_UNIFORM_SCALAR_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`)) THENL
      [path 336;path 320]));;
