(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let mldsa_signing_packed_rows k bytes =
  let n=mk_small_numeral in
  let at=vsubst[n k,`k:num`;n bytes,`packedstride:num`;n(k*bytes),`total:num`] in
  prove(at `!P. (!j. j<k ==> !i. i<packedstride ==> P(packedstride*j+i)) ==> !i. i<total ==> P i`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC (at `i DIV packedstride`)) THEN
    ASM_SIMP_TAC[RDIV_LT_EQ;ARITH] THEN DISCH_THEN(MP_TAC o SPEC (at `i MOD packedstride`)) THEN
    REWRITE_TAC[MOD_LT_EQ;ARITH_EQ;DIVISION_SIMP]);;

let mldsa_signing_decompose_vec name entry sites decpc packpc k bytes frame saved
    scalar scalar_pack lowpart highpart packw1 =
  let n=mk_small_numeral in
  let composed=list_mk_icomb "o" [packw1;highpart] in
  let at=vsubst[n entry,`entry:num`;n(256*k),`coeffs:num`;n(1024*k),`polys:num`;n(bytes*k),`packed:num`;
    n bytes,`packedstride:num`;n frame,`framebytes:num`;lowpart,`lo:(num->int32)->num->int32`;
    composed,`encoder:(num->int32)->num->byte`] in
  prove (at `!d a h pc stackpointer ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 h /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [d,packed;a,polys;h,1024;word_sub stackpointer (word framebytes),framebytes;word pc,libmldsa_size] ==>
    ?delta. !e x cp ms rb. ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s=word(pc+entry) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [d;a;h] s /\
           (!i. i<coeffs ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s=e)
      (\s. read PC s=ra /\
           (!i. i<coeffs ==> read(memory :> bytes32(word_add a (word(4*i)))) s = mld_polyvec_map lo x i) /\
           (!i. i<packed ==> read(memory :> bytes8(word_add d (word i))) s =
             mld_sign_w1 encoder packedstride x i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [d,packed;a,polys;h,1024;word_sub stackpointer (word framebytes),framebytes]
                                    [d,packed;a,polys;h,1024;word_sub stackpointer (word framebytes),framebytes])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,packed);memory :> bytes(a,polys);
           memory :> bytes(h,1024);memory :> bytes(word_sub stackpointer (word framebytes),framebytes)])`,
  let exec=MLDSA_SIGNING_EXEC name (entry,last sites+4) in
  let call k =
    let j=k/2 and pack=k mod 2=1 in
    let site=el k sites and prev=if k=0 then entry-4 else el(k-1) sites in
    let step a=(a-entry)/4+k+1 in
    let x=if j=0 then `x:num->int32` else vsubst[n(256*j),`q:num`] `\i. (x:num->int32)(q+i)` in
    RV32_IMAGE_STEPS_TAC exec (step(prev+4)--(step site-1)) THEN
    RV32_JALR_STEP_TAC exec (vsubst[n(if pack then packpc else decpc),`pc0:num`] `word(pc+pc0):int32`) (step site) THEN
    MLDSA_SPONGE_CALL_TAC exec (if pack then "pack" else "decompose")
      [`read events s`;`read A0 s`;`read A1 s`;(if pack then mk_comb(highpart,x) else x);
       `pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] (step site+1) in
  let rows th = map (fun j->REWRITE_RULE[mld_poly_of;ADD_CLAUSES;MULT_CLAUSES;ETA_AX;o_THM]
    (CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (SPEC(n j) th))) (0--(k-1)) in
  let low=rows(SPECL[lowpart;`x:num->int32`] MLD_POLYVEC_MAP_COEFF) in
  let packed=rows(SPECL[n bytes;composed;`x:num->int32`] MLD_POLYVEC_PACK_COEFF) in
  let offs=map (fun j->SPEC (n(bytes*j)) (WORD_RULE
    `!q. word_add d (word(q+i)):int32=word_add (word_add d (word q)) (word i)`)) (1--(k-1)) in
  let witness label th=X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  witness "decompose" scalar THEN
  witness "pack" scalar_pack THEN
  MAP_EVERY X_GEN_TAC [`d:int32`;`a:int32`;`h:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[WORD_RULE(at `word_sub (word_add sp (word framebytes)) (word framebytes):int32=sp`);PAIRWISE;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC saved THEN POLYVEC_SPLIT_TAC k THEN RULE_ASSUM_TAC(REWRITE_RULE(mldsa_vec_word_offsets k)) THEN
  MAP_EVERY call (0--(2*k-1)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [POLYVEC_JOIN_TAC k THEN ASM_SIMP_TAC(low @ mldsa_vec_word_offsets k);
    MATCH_MP_TAC (mldsa_signing_packed_rows k bytes) THEN POLYVEC_CASES_TAC THEN ASM_SIMP_TAC(mld_sign_w1::packed @ offs);
    MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[]);;
