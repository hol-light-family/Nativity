(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_4x_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_uniform_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_rho_copy_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_layout_spec.ml";;

(* Seven four-lane calls produce the first 28 polynomials. The last two
   scalar calls use columns 3 and 4 of row 5. *)
let MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let pc=`pc:num` and mat=`mat:int32` and src=`src:int32` and rho=`rho:num` in
  let stmt=`!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !mat src rho pc stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\
    aligned 4 mat /\ aligned 4 mc /\ aligned 4 mf /\ mld_matrix_terminates 6 5 rho /\
    nonoverlapping (word_sub stackpointer (word 5072),5072) (mat,30720) /\
    nonoverlapping (word_sub stackpointer (word 5072),5072) (src,32) /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word 5072),5072;mat,30720] [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e mr. ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
          read PC s=word(pc + mldsa65_polyvec_matrix_expand_eager) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [mat;src] s /\
          read(memory :> bytes(src,32)) s=rho /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=ra /\ (!i. i<7680 ==> read(memory :> bytes32(word_add mat (word(4*i)))) s=mld_polyvec_matrix_expand 5 rho i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [src,32;word_sub stackpointer (word 5072),5072;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el] [mat,30720;word_sub stackpointer (word 5072),5072])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(mat,30720);memory :> bytes(word_sub stackpointer (word 5072),5072)])` in
  let exec=MLDSA_SIGNING_EXEC "mldsa65_polyvec_matrix_expand_eager"
    (layout_range "mldsa65_polyvec_matrix_expand_eager") in
  let num=mk_small_numeral and all=0--3 in
  let addr n=vsubst[num n,`n:num`] `word_add base (word n):int32` in
  let ip n=vsubst[num n,`n:num`] `word(pc+n):int32` in
  let block r=vsubst[num r,`r:num`] `\j:num. word_add mat (word(1024*(4*r+j))):int32` in
  let inputs g=vsubst[num g,`g:num`] `\j:num. mld_matrix_seed rho ((4*g+j) DIV 5) ((4*g+j) MOD 5)` in
  let ars=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES] in
  let simps=[C_ARGUMENTS;LET_DEF;LET_END_DEF;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] in
  let norm=CONV_RULE(DEPTH_CONV NUM_RED_CONV) o REWRITE_RULE ars o CONV_RULE(DEPTH_CONV NUM_RED_CONV) o
    BETA_RULE o CONV_RULE(DEPTH_CONV EXPAND_CASES_CONV) o REWRITE_RULE simps in
  let sub a b=WORD_RULE(vsubst[addr a,`p:int32`;num b,`b:num`;addr(a-b),`q:int32`] `word_sub p (word b):int32=q`) in
  let byteval=CONV_RULE(DEPTH_CONV NUM_RED_CONV)(REWRITE_RULE[DIMINDEX_256;GSYM BYTES256_WBYTES]
    (INST_TYPE[`:256`,`:N`] VAL_READ_WBYTES)) in
  let wordvalue=prove(`!s:riscvstate p. val(read(memory :> bytes256 p) s)=read(memory :> bytes(p,32)) s`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE;byteval]) in
  let mask=WORD_RULE `word_add (word_add base (word 4400)) (word 352):int32=word_add base (word 4752) /\
                     word_add (word_add base (word 4400)) (word 336):int32=word_add base (word 4736)` in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab^"_events",type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let st j=mk_var("s"^string_of_int j,`:riscvstate`) in
  let ev j=mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,st j) in
  let restore j=RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (st j) in
  let prepare n lab th = MP_TAC(REWRITE_RULE[sub n 4736;sub n 1456;WORD_ADD_0](norm th)) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);ALL_TAC] THEN
   DISCH_THEN(witness lab) in
  let bytes n g j state =
    let poly=4*g+j in
    let t=REWRITE_RULE ars (SPECL [st state;addr(n+64*j);rho;num(poly/5);num(poly mod 5)] MLDSA_RV32_MATRIX_SEED34_BYTES) in
    MP_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) t) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC in
  let sample n g =
    let q=37+4*g in
    LABEL_TAC "setup" (CONV_RULE(DEPTH_CONV NUM_RED_CONV)(SPEC(num g) MLDSA65_MATRIX_EXPAND_GROUP_CALL)) THEN
    MLDSA_SIGNING_CALL_TAC ~simps:ars exec "setup" [pc;addr n;mat;`read events s`] q THEN
    MAP_EVERY(fun j->bytes n g j q)all THEN restore q THEN
    REMOVE_THEN("group"^string_of_int g) (MP_TAC o norm o SPECL[ev q;`mc:int32`;`mr:int32`]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(q+1)) THEN
    RV32_IMAGE_STEPS_TAC exec [q+2;q+3] in
  let scalar n col =
    let q=65+2*(col-3) in
    let setup=if col=3 then MLDSA65_MATRIX_EXPAND_TAIL_28_CALL else MLDSA65_MATRIX_EXPAND_TAIL_29_CALL in
    LABEL_TAC "tail" setup THEN MLDSA_SIGNING_CALL_TAC ~simps:ars exec "tail" [pc;addr n;mat;`read events s`] q THEN
    MP_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(REWRITE_RULE ars(SPECL[st q;addr n;rho;num 5;num col] MLDSA_RV32_MATRIX_SEED34))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN restore q THEN
    REMOVE_THEN("scalar"^string_of_int col) (MP_TAC o norm o SPECL[ev q;`mc:int32`;`mr:int32`]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(q+1)) in
  let memcpy n j =
    let q=16+6*j in
    RV32_IMAGE_STEPS_TAC exec (q--(q+3)) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "plt_memcpy")) (q+4) THEN restore(q+4) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    MLDSA_SIGNING_CALL_TAC exec "copy" [`read events s`;pc;addr(n+64*(j+1));src;`word 32:int32`;rho;`read RA s`] (q+5) in
  let apply n =
    SUBGOAL_THEN(mk_comb(`aligned 16:int32->bool`,addr n)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    prepare n "rho" (SPECL[pc;addr n;src] MLDSA65_MATRIX_RHO_COPY) THEN
    MAP_EVERY(fun r->USE_THEN "sampler" (prepare n ("group"^string_of_int r) o
      SPECL[block r;addr n;inputs r;pc;addr n;ip 0xdef0])) (0--6) THEN
    MAP_EVERY(fun col->USE_THEN "one" (prepare n ("scalar"^string_of_int col) o
      SPECL[vsubst[num(1024*(25+col)),`off:num`] `word_add mat (word off):int32`;addr n;
        vsubst[num col,`col:num`] `mld_matrix_seed rho 5 col`;pc;addr n;ip(if col=3 then 0xdf18 else 0xdf38)])) [3;4] THEN
    X_META_EXISTS_TAC(genvar `:(32 address_uarch_event)list`) THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports:[`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] (map(fun j->parse_term("S"^string_of_int j)) (0--7)) THEN
    SUBGOAL_THEN `read(memory :> bytes256 src) s0=word rho /\ val(word rho:int256)=rho` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `read(memory :> bytes(src,32)) s0=rho` THEN REWRITE_TAC[GSYM wordvalue] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[WORD_VAL];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--14) THEN REMOVE_THEN "rho" (MP_TAC o SPECL[ev 14;`word rho:int256`]) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec "s15" THEN
    SUBGOAL_THEN (vsubst[addr n,`p:int32`] `read(memory :> bytes(p,32)) (s15:riscvstate)=rho`) ASSUME_TAC THENL
      [REWRITE_TAC[GSYM wordvalue] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MAP_EVERY(memcpy n)(0--2) THEN RV32_IMAGE_STEPS_TAC exec (34--36) THEN MAP_EVERY(sample n)(0--6) THEN
    MAP_EVERY(scalar n)[3;4] THEN
    RV32_IMAGE_STEPS_TAC exec (69--72) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "plt_memset")) 73 THEN restore 73 THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;pc;addr n;`word 0:int32`;`word 256:int32`;`read RA s`] 74 THEN
    RV32_IMAGE_STEPS_TAC exec (75--86) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC MLDSA65_MATRIX_LAYOUT THEN
      MATCH_MP_TAC(MESON[] `(!r. r<6 ==> !c. c<5 ==> P r c) ==> (!r c. r<6 /\ c<5 ==> P r c)`) THEN
      CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[WORD_ADD_0];
      CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (witness "copy" o MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL))
    (fun ext->witness "fill" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) ext) THEN
      LABEL_TAC "one" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext) THEN
      LABEL_TAC "sampler" (MATCH_MP(SPEC_ALL MLDSA_NATIVE_POLY_UNIFORM_4X_CLANG21_O2_IMAGE_SUBROUTINE_FULL) ext))) THEN
    MAP_EVERY X_GEN_TAC [mat;src;rho;pc] THEN WORD_FORALL_OFFSET_TAC 5072 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC(simps@[WORD_RULE `word_sub (word_add base (word 5072)) (word 5072):int32=base`]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN SUBGOAL_THEN `aligned 4 (word pc:int32) /\ aligned 16 (word_add base (word 4400):int32)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MP_TAC(ASSUME `mld_matrix_terminates 6 5 rho`) THEN REWRITE_TAC[mld_matrix_terminates] THEN
    DISCH_THEN(fun th->MAP_EVERY (fun r->MAP_EVERY(fun j->
      ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)(SPECL[num r;num j] th)))(0--4))(0--5)) THEN
    DISJ_CASES_THEN ASSUME_TAC(REWRITE_RULE[mask] (MATCH_MP(SPEC(addr 4400) MLDSA_UNIFORM_LOCAL_SP)
     (ASSUME `aligned 16 (word_add base (word 4400):int32)`))) THENL [apply 4752;apply 4736]));;
