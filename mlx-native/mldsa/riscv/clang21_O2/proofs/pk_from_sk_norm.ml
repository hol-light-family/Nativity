(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_chknorm_image_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_polyvec.ml";;

(* This routine decodes each s2 polynomial into the same 1024-byte
   workspace. It accumulates every scalar norm check before returning. *)
let mldsa_pk_from_sk_s2_norm entry finish stride decoder target scalar sites =
  let n=mk_small_numeral and k=length sites in
  let exec=MLDSA_SIGNING_EXEC ("polyveck_unpack_eta_chknorm_"^string_of_int k) (entry,finish) in
  let at=vsubst[n entry,`entry:num`;n k,`k:num`;n(k*stride),`total:num`;n stride,`stride:num`;decoder,`unpack:(num->byte)->num->int32`] in
  let w lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let regs=map(fun j->parse_term("S"^string_of_int j)) (0--4) and pc=`pc:num` in
  let imports=[`mc:num`;`mf:num`;`mr:num`] and dst=`tmp:int32` and src=`src:int32` in
  let ip j=vsubst[n j,`j:num`] `word(pc+j):int32` in
  let rec steps j start=function
   | []->RV32_IMAGE_STEPS_TAC exec (start--((finish-entry)/4+2*k))
   | site::rest->
    let pos=(site-entry)/4+1+2*j and off=n(stride*j) in
    let ptr=if j=0 then src else vsubst[off,`off:num`] `word_add src (word off):int32` and
        x=if j=0 then `x:num->byte` else vsubst[off,`off:num`] `\i. (x:num->byte)(off+i)` in
    let f=vsubst[n j,`j:num`] (at `mld_poly_of(mld_polyvec_unpack stride unpack x) j`) in
    let st=mk_var("s"^string_of_int pos,`:riscvstate`) in
    RV32_IMAGE_STEPS_TAC exec (start--(pos-1)) THEN RV32_JALR_STEP_TAC exec (ip target) pos THEN
    SUBGOAL_THEN (rhs(concl(BETA_RULE(REFL(vsubst[st,`s:riscvstate`;ptr,`ptr:int32`;x,`xs:num->byte`;n stride,`len:num`]
      `!i. i<len ==> read(memory :> bytes8(word_add ptr (word i))) s=xs i`))))) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      FIRST_ASSUM(fun th->if is_forall(concl th) && rand(lhand(snd(dest_forall(concl th))))=n(k*stride) then MATCH_MP_TAC th else failwith "packed s2") THEN ASM_ARITH_TAC;ALL_TAC] THEN
    MLDSA_SPONGE_CALL_TAC exec "unpack" ([`read events s`;dst;ptr;x;pc]@imports@[`read RA s`]) (pos+1) THEN
    RV32_IMAGE_STEPS_TAC exec ((pos+2)--(pos+4)) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "mldsa_poly_chknorm")) (pos+5) THEN
    let st=mk_var("s"^string_of_int(pos+5),`:riscvstate`) in
    SUBGOAL_THEN (vsubst[st,`s:riscvstate`;f,`f:num->int32`]
      `!i. i<256 ==> read(memory :> bytes32(word_add tmp (word(4*i)))) s=f i`) ASSUME_TAC THENL
      [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[mld_polyvec_unpack;MLD_POLY_OF_POLYVEC] THEN
       CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[ADD_CLAUSES;ETA_AX];ALL_TAC] THEN
    MLDSA_SPONGE_CALL_TAC exec "norm" ([`read events s`;dst;`b:int32`;f;pc;`read RA s`]@imports) (pos+6) THEN
    steps(j+1)(pos+7)rest in
  prove(at `!pc tmp src sp ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 tmp /\ aligned 4 ra /\
    nonoverlapping (tmp,1024) (word_sub sp (word 32),32) /\
    ALLPAIRS nonoverlapping [tmp,1024;word_sub sp (word 32),32] [word pc,libmldsa_size;src,total] ==>
    ?delta. !e x b mc mf mr. ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
           read PC s=word(pc+entry) /\ read SP s=sp /\ read RA s=ra /\ C_ARGUMENTS [src;b;tmp] s /\
           (!j. j<total ==> read(memory :> bytes8(word_add src (word j))) s=x j) /\ read events s=e)
      (\s. read PC s=ra /\ C_RETURN s=mld_polyvec_chknorm k (mld_polyvec_unpack stride unpack x) b /\
           read events s=APPEND delta e /\ memaccess_inbounds delta [tmp,1024;src,total;word_sub sp (word 32),32] [tmp,1024;word_sub sp (word 32),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(tmp,1024);memory :> bytes(word_sub sp (word 32),32)])`,
    w "unpack" scalar THEN w "norm" MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    MAP_EVERY X_GEN_TAC [pc;dst;src] THEN WORD_FORALL_OFFSET_TAC 32 THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;
      WORD_RULE `word_sub (word_add base (word 32)) (word 32):int32=base`] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports regs THEN steps 0 1 sites THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN CONJ_TAC THENL
     [MAP_EVERY(fun i->ONCE_REWRITE_TAC[num_CONV(n i)] THEN REWRITE_TAC[mld_polyvec_chknorm]) (rev(1--k)) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[WORD_OR_0] THEN CONV_TAC WORD_RULE;
      CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]]);;
