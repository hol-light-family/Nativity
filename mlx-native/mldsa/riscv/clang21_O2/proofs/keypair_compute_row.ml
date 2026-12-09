(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_poly_add_sub_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_reduce_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_caddq_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_power2round_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyt1_pack_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyt0_pack_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Loop body used by the larger parameter sets. The three encoding
   pointers already refer to the current row upon entry. *)
let mldsa_keypair_compute_row k l p unpackfn entry rowaddr unpackaddr rowth unpackth row =
  let n=mk_small_numeral and size=148 in
  let hi_off=320*row and lo_off=416*row and s2_off=p*row in
  let bind=vsubst[n entry,`entry:num`;n(entry+size),`exit:num`;n row,`row:num`;n l,`cols:num`;
    n(256*l),`width:num`;n(256*k*l),`matrix_len:num`;n(2128+1024*k*l),`extent:num`;
    n(1024*l),`shlen:num`;n(k*p),`s2len:num`;n(320*k),`t1len:num`;n(416*k),`t0len:num`;
    n p,`packed:num`;unpackfn,`unpack:(num->byte)->num->int32`;
    n hi_off,`hi_off:num`;n lo_off,`lo_off:num`;n s2_off,`s2_off:num`] in
  let stmt=bind `!pc sp t1 t0 sh s2. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 sh /\
    PAIRWISE nonoverlapping [word_sub sp (word 48),extent;t1,t1len;t0,t0len;sh,shlen;s2,s2len] /\
    ALL (nonoverlapping (word pc,libmldsa_size)) [word_sub sp (word 48),extent;t1,t1len;t0,t0len;sh,shlen] ==>
    ?delta. !e rho (Y:num->int32) (B:num->byte) mc ms rb. ensures riscv
    (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc ms rb) /\
         read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=word_add s2 (word s2_off) /\ read S2 s=sh /\
         read S3 s=word_add t0 (word lo_off) /\ read S4 s=word_add t1 (word hi_off) /\ read S5 s=word row /\
         (!j. j<matrix_len ==> read(memory :> bytes32(word_add (word_add sp (word 2080)) (word(4*j)))) s=mld_polyvec_matrix_expand cols rho j) /\
         (!j. j<width ==> read(memory :> bytes32(word_add sh (word(4*j)))) s=Y j) /\
         (!j. j<packed ==> read(memory :> bytes8(word_add s2 (word(s2_off+j)))) s=B(s2_off+j)) /\ read events s=e)
    (\s. let u=mld_compute_t cols unpack packed rho Y B in
         read PC s=word(pc+exit) /\
         (!j. j<320 ==> read(memory :> bytes8(word_add t1 (word(hi_off+j)))) s=
            mld_polyvec_pack 320 mld_polyt1_pack (mld_polyvec_map mld_poly_power2round_hi u) (hi_off+j)) /\
         (!j. j<416 ==> read(memory :> bytes8(word_add t0 (word(lo_off+j)))) s=
            mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo u) (lo_off+j)) /\
         read events s=APPEND delta e /\ memaccess_inbounds delta
           [word_sub sp (word 48),extent;sh,shlen;s2,s2len;t1,t1len;t0,t0len;word(pc + rodata_mld_zetas),1024]
           [word_sub sp (word 48),48;word_add sp (word 32),2048;word_add t1 (word hi_off),320;word_add t0 (word lo_off),416])
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);memory :> bytes(word_add sp (word 32),2048);
                memory :> bytes(word_add t1 (word hi_off),320);memory :> bytes(word_add t0 (word lo_off),416)])` in
  let exec=MLDSA_SIGNING_EXEC ("keypair_compute_row_" ^ string_of_int entry ^ "_" ^ string_of_int row) (entry,entry+size) in
  let addr p k=if k=0 then p else vsubst[p,`p:int32`;n k,`k:num`] `word_add p (word k):int32` in
  let loc=addr `base:int32` and ip k=vsubst[n k,`k:num`] `word(pc+k):int32` in
  let top=loc 48 and hi=loc 80 and lo=loc 1104 and mat=loc 2128 in
  let pc=`pc:num` and e=`read events s` and ra=`read RA s` and imports=[`mc:num`;`ms:num`;`rb:num`] in
  let nr=mk_small_numeral row and y=`Y:num->int32` and matrix=bind `mld_polyvec_matrix_expand cols rho` in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MULT_CLAUSES;WORD_ADD_0;WORD_SUB_0;ETA_AX;
          WORD_RULE `word_sub (word_add base (word 48)) (word 48):int32=base`;
          WORD_RULE `word_sub (word_add base (word 48)) (word 16):int32=word_add base (word 32)`] in
  let norm=REWRITE_RULE[ADD_CLAUSES;MULT_CLAUSES;ETA_AX;WORD_ADD_0] o CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE ar in
  let model th=norm(SPECL[n l;unpackfn;n p;`rho:num`;y;`B:num->byte`;nr] th) in
  let dot_coeff=norm(SPECL[n l;matrix;y;nr] MLD_POLYVEC_MATRIX_POINTWISE_MONTGOMERY_COEFF) in
  let dot=rator(rhs(snd(dest_imp(snd(dest_forall(concl dot_coeff)))))) in
  let inv=mk_comb(`mld_poly_invntt_tomont`,dot) in
  let stream=rhs(concl(REWRITE_CONV[ADD_CLAUSES;ETA_AX](vsubst[n s2_off,`off:num`] `\j. (B:num->byte)(off+j)`))) in
  let unpack=mk_comb(unpackfn,stream) in
  let sum=list_mk_comb(`mld_poly_add`,[inv;unpack]) in
  let red=mk_comb(`mld_poly_reduce`,sum) in let can=mk_comb(`mld_poly_caddq`,red) in
  let high=mk_comb(`mld_poly_power2round_hi`,can) and low=mk_comb(`mld_poly_power2round_lo`,can) in
  let targets=[rowaddr;layout "mldsa_poly_invntt_tomont";unpackaddr;layout "mldsa_poly_add";
    layout "mldsa_poly_reduce";layout "mldsa_poly_caddq";layout "mldsa_poly_power2round";
    layout "mldsa_polyt1_pack";layout "mldsa_polyt0_pack"] in
  let points=[6;9;13;17;20;23;28;32;36] in
  let inputs=[[e;lo;mat;`sh:int32`;nr;matrix;y;pc;top;ra]@imports;
    [e;lo;dot;pc]@imports@[top;ra];
    [e;hi;addr `s2:int32` s2_off;stream;pc]@imports@[ra];
    [e;lo;hi;inv;unpack;pc;ra]@imports;[e;lo;sum;pc;ra]@imports;[e;lo;red;pc;ra]@imports;
    [e;hi;lo;can;pc;ra]@imports;
    [e;addr `t1:int32` (320*row);hi;high;pc;top;ra]@imports;
    [e;addr `t0:int32` (416*row);lo;low;pc;top;ra]@imports] in
  let ths=[rowth;
           MLDSA_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
           unpackth;
           MLDSA_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_FULL;MLDSA_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
           MLDSA_NATIVE_POLY_CADDQ_CLANG21_O2_IMAGE_SUBROUTINE_FULL;MLDSA_NATIVE_POLY_POWER2ROUND_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
           MLDSA_NATIVE_POLYT1_PACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL;MLDSA_NATIVE_POLYT0_PACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL] in
  let name j="c"^string_of_int j in
  let apply j=let k=el j points+j+1 and prev=if j=0 then 0 else el(j-1)points+j+1 in
    RV32_IMAGE_STEPS_TAC exec ((prev+1)--(k-1)) THEN RV32_JALR_STEP_TAC exec (ip(el j targets)) k THEN RULE_ASSUM_TAC norm THEN
    MLDSA_SPONGE_CALL_TAC ~simps:ar exec (name j) (el j inputs) (k+1) THEN
    (if j=0 then RULE_ASSUM_TAC(SIMP_RULE[dot_coeff]) else ALL_TAC) in
  prove(stmt,MAP_EVERY(fun j->let th=el j ths in X_CHOOSE_THEN(mk_var(name j,type_of(fst(dest_exists(concl th))))) (LABEL_TAC(name j)) th)(0--8) THEN
    X_GEN_TAC pc THEN WORD_FORALL_OFFSET_TAC 48 THEN X_GEN_TAC `base:int32` THEN REPEAT GEN_TAC THEN
    REWRITE_TAC(ar@[LET_DEF;LET_END_DEF;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    MAP_EVERY apply (0--8) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[model MLD_COMPUTE_T_PACK_T1;model MLD_COMPUTE_T_PACK_T0;ETA_AX] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
