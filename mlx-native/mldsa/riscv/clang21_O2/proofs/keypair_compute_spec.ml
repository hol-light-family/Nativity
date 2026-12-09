(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_clear_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_KEYPAIR_COMPUTE_LOCAL_SP_STMT =
 `!base:int32. aligned 16 base ==>
   word_and (word_add base (word 5088)) (word 4294967264)=word_add base (word 5088) \/
   word_and (word_add base (word 5088)) (word 4294967264)=word_add base (word 5072)`;;

let MLDSA_KEYPAIR_COMPUTE_LOCAL_SP = assume_spec MLDSA_KEYPAIR_COMPUTE_LOCAL_SP_STMT;;

(* After expansion the body advances three encoding pointers and repeats
   for every row. The aligned local SP leaves 5072 bytes for expansion.
   The packed s2 input is read-only and may point into the loaded image. *)
let mldsa_keypair_compute_pack k l p unpack entry finish matrixpc matrix rows clear =
  let n=mk_small_numeral and matlen=1024*k*l in
  let frame=matlen+2112 in let depth=frame+5088 in
  let bind=vsubst[n k,`rows:num`;n l,`cols:num`;n p,`p_num:num`;n matlen,`matlen:num`;
    n frame,`frame:num`;n depth,`depth:num`;n(k*p),`s2len:num`;n(320*k),`t1len:num`;
    n(416*k),`t0len:num`;n(1024*l),`shlen:num`;n(256*l),`words:num`;n entry,`entry:num`;
    unpack,`unpack:(num->byte)->num->int32`] in
  let stmt=bind `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !t1 t0 sh s2 src rho pc stackpointer ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 sh /\ aligned 4 mc /\ aligned 4 mf /\ mld_matrix_terminates rows cols rho /\
      PAIRWISE nonoverlapping [word_sub stackpointer (word depth),depth;t1,t1len;t0,t0len;sh,shlen;s2,s2len] /\
      ALL (nonoverlapping (word pc,libmldsa_size)) [word_sub stackpointer (word depth),depth;t1,t1len;t0,t0len;sh,shlen] /\
      nonoverlapping (word_sub stackpointer (word depth),depth) (src,32) /\
      ALLPAIRS nonoverlapping [word_sub stackpointer (word depth),depth;t1,t1len;t0,t0len] [ea,el] ==>
    ?delta. !e (Y:num->int32) (B:num->byte) rb. ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
          read PC s=word(pc+entry) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [t1;t0;sh;s2;src] s /\
          read(memory :> bytes(src,32)) s=rho /\ read(memory :> bytes(ea,el)) s=ev /\
          (!i. i<words ==> read(memory :> bytes32(word_add sh (word(4*i)))) s=Y i) /\
          (!r. r<rows ==> !j. j<p_num ==> read(memory :> bytes8(word_add s2 (word(p_num*r+j)))) s=B(p_num*r+j)) /\ read events s=e)
     (\s. let u=mld_compute_t cols unpack p_num rho Y B in
          let work=word_and (word_sub stackpointer (word frame)) (word 4294967264) in
          read PC s=ra /\
          (!r. r<rows ==> !j. j<320 ==> read(memory :> bytes8(word_add t1 (word(320*r+j)))) s=
              mld_polyvec_pack 320 mld_polyt1_pack (mld_polyvec_map mld_poly_power2round_hi u) (320*r+j)) /\
          (!r. r<rows ==> !j. j<416 ==> read(memory :> bytes8(word_add t0 (word(416*r+j)))) s=
              mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo u) (416*r+j)) /\
          read(memory :> bytes(word_add work (word 32),1024)) s=0 /\
          read(memory :> bytes(word_add work (word 1056),1024)) s=0 /\
          read(memory :> bytes(word_add work (word 2080),matlen)) s=0 /\
          read events s=APPEND delta e /\ memaccess_inbounds delta
             [word_sub stackpointer (word depth),depth;t1,t1len;t0,t0len;sh,shlen;s2,s2len;src,32;
              word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
             [word_sub stackpointer (word depth),depth;t1,t1len;t0,t0len])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub stackpointer (word depth),depth);
       memory :> bytes(t1,t1len);memory :> bytes(t0,t0len)])` in
  let exec=MLDSA_SIGNING_EXEC ("mld_compute_pack_t0_t1_" ^ string_of_int entry) (entry,finish) in
  let n=mk_small_numeral and pc=`pc:num` and src=`src:int32` and ra=`ra:int32` in
  let loc k=if k=0 then `base:int32` else vsubst[n k,`k:num`] `word_add base (word k):int32` in
  let top=loc depth and restore=loc(depth-2032) and pk=`t1:int32` and sk=`t0:int32` and sh=`sh:int32` and s2=`s2:int32` in
  let sub k z=WORD_RULE(vsubst[loc k,`p:int32`;n z,`z:num`;loc(k-z),`q:int32`] `word_sub p (word z):int32=q`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_ASSOC;ADD_CLAUSES;MULT_CLAUSES;LET_DEF;LET_END_DEF;
          sub depth depth;sub depth frame;sub depth 2032;sub 21584 16496] in
  let c4=DEPTH_CONV(fun t->if is_forall t && rand(lhand(snd(dest_forall t)))=n k then EXPAND_CASES_CONV t else failwith "not a row") in
  let norm k=REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o
    REWRITE_RULE(ar@[sub k 48;sub k 5072;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o CONV_RULE c4 in
  let trace label th=X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let prep k lab th=MP_TAC(norm k th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(trace lab)] in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let reg j=mk_mconst("S"^string_of_int j,`:(riscvstate,int32)component`) in
  let saved=mk_abs(`j:num`,itlist(fun j rest->mk_cond(mk_eq(`j:num`,n j),mk_var("S"^string_of_int j^"_init",`:int32`),rest))
    (0--5) `S6_init:int32`) in
  let big k lab args j=
    let st=mk_var("s"^string_of_int(j-1),`:riscvstate`) in RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    REMOVE_THEN lab (MP_TAC o norm k o SPECL((list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st])::args)) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let apply localoff=
    let nr=k and k=localoff in
    USE_THEN "matrix" (prep k "expanded" o SPECL[loc(k+2080);src;`rho:num`;pc;loc k;vsubst[n(entry+92),`next:num`] `word(pc+next):int32`]) THEN
    MAP_EVERY(fun j->prep k ("row"^string_of_int j) (SPECL[pc;loc k;pk;sk;sh;s2](el j rows)))(0--(nr-1)) THEN
    USE_THEN "clear" (prep k "wiped" o SPECL[pc;loc k;restore;ra]) THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports (map reg (0--6)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--22) THEN RV32_JALR_STEP_TAC exec (vsubst[n matrixpc,`next:num`] `word(pc+next):int32`) 23 THEN
    RULE_ASSUM_TAC(norm k) THEN big k "expanded" [`rb:int32`] 24 THEN RV32_IMAGE_STEPS_TAC exec [25;26] THEN
    MAP_EVERY(fun j->let q=27+6*j in
      big k ("row"^string_of_int j) ([`rho:num`;`Y:num->int32`;`B:num->byte`]@imports) q THEN
      RV32_IMAGE_STEPS_TAC exec ((q+1)--(q+5)) THEN RULE_ASSUM_TAC(norm k))(0--(nr-1)) THEN
    (let q=26+6*nr in RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int q,`:riscvstate`)) THEN
     FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
     big k "wiped" [saved] (q+1)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ar THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    LABEL_TAC "matrix" (MATCH_MP(SPEC_ALL matrix) h) THEN
    LABEL_TAC "clear" (MATCH_MP(SPEC_ALL clear) (CONJUNCT2 h))) THEN
    MAP_EVERY X_GEN_TAC [pk;sk;sh;s2;src;`rho:num`;pc] THEN WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;ra] THEN
    REWRITE_TAC(ar@[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES]) THEN
    CONV_TAC c4 THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISJ_CASES_THEN ASSUME_TAC(MATCH_MP(SPEC `base:int32` MLDSA_KEYPAIR_COMPUTE_LOCAL_SP) (ASSUME `aligned 16 (base:int32)`)) THENL
     [apply 5088;apply 5072]);;
