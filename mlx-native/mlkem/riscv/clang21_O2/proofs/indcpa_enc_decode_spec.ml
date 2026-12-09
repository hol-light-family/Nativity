(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_rho_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_slices.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_frommsg_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k4_spec.ml";;

let RV32_ENC_KEY_DIGIT_STMT =
 `!ek k i. LENGTH ek=384*k+32 /\ i<256*k ==>
     (num_of_bytelist(mlkem_slice 0 (384*k) ek) DIV 2 EXP (12*i)) MOD 2 EXP 12 =
     (num_of_bytelist ek DIV 2 EXP (12*i)) MOD 2 EXP 12`;;

let RV32_ENC_KEY_DIGIT = assume_spec RV32_ENC_KEY_DIGIT_STMT;;

let RV32_INDCPA_ENC_DECODE_RULE k =
  let entry,frompk,last,rhooff,live=match k with
   | 2->0x8c2c,0x8c68,0x8de0,8224,[`S4`,1056;`S5`,8252;`S7`,5180]
   | 3->0xc024,0xc054,0xc1cc,13088,[`S5`,13116;`S8`,1312]
   | 4->0x3734,0x3770,0x38e4,18976,[`S6`,8764;`S7`,19004]
   | _->failwith "Unsupported ML-KEM rank" in
  let tt=1568+1280*k and mu=544+256*k in
  let num=mk_small_numeral in
  let at=vsubst(map(fun(v,n)->num n,mk_var(v,`:num`)) ["entry",entry;"last",last;"rhooff",rhooff;"size",rhooff+48;
     "pre",384*k;"pksize",384*k+32;"mu",mu;"tt",tt;"n",256*k;"ttsize",512*k]) in
  let live=list_mk_abs([`sp:int32`;`s:riscvstate`],list_mk_conj(map(fun(reg,n)->vsubst[reg,`reg:(riscvstate,int32)component`;
               num n,`off:num`] `read (reg:(riscvstate,int32)component) s=word_add sp (word off)`) live)) in
  let stmt=at(vsubst[live,`live:int32->riscvstate->bool`]
   `?f. !e sp ct msg pk coins ek m pc mc mf mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 32 sp /\ LENGTH ek=pksize /\
      nonoverlapping (pk,pksize) (word pc,libmlkem_size) /\
      ALL (nonoverlapping (word_sub sp (word 16),size)) [pk,pksize;msg,32;word pc,libmlkem_size] ==>
      ensures riscv
       (\s. ALL (\(p,bs).bytes_loaded s p bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s=word(pc+entry) /\ read SP s=sp /\ C_ARGUMENTS [ct;msg;pk;coins] s /\
            read(memory :> bytes(pk,pksize)) s=num_of_bytelist ek /\ read(memory :> bytes(msg,32)) s=m /\ read events s=e)
       (\s. read PC s=word(pc+last) /\ read S1 s=ct /\ read S2 s=coins /\ live sp s /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(tt+2*i)))) s=word((num_of_bytelist ek DIV 2 EXP (12*i)) MOD 2 EXP 12)) /\
            (!i. i<256 ==> read(memory :> bytes16(word_add sp (word(mu+2*i)))) s=word((3329*(m DIV 2 EXP i) MOD 2+1) DIV 2)) /\
            read(memory :> bytes(word_add sp (word rhooff),32)) s=num_of_bytelist(mlkem_slice pre 32 ek) /\
            (?es. read events s=APPEND es e /\ es=f sp msg pk pc /\
              memaccess_inbounds es [pk,pksize;msg,32;word_sub sp (word 16),16;word_add sp (word tt),ttsize;
                 word_add sp (word mu),512;word_add sp (word rhooff),32]
                [word_sub sp (word 16),16;word_add sp (word tt),ttsize;word_add sp (word mu),512;word_add sp (word rhooff),32]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
        MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_add sp (word tt),ttsize);
                   memory :> bytes(word_add sp (word mu),512);memory :> bytes(word_add sp (word rhooff),32)])`) in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_indcpa_enc") in
  let from=el (k-2) [MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
                     MLKEM_NATIVE_POLYVEC_FROMBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
                     MLKEM_NATIVE_POLYVEC_FROMBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL] in
  let copy=el(k-2)[RV32_ENC_RHO_K2;RV32_ENC_RHO_K3;RV32_ENC_RHO_K4] in
  let st i=mk_var("s"^string_of_int i,`:riscvstate`) and norm=RV32_KEYPAIR_LOCAL_NORM in
  let image i=RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (st i) in
  let first=(frompk-entry)/4+1 and msglen=if k=4 then 4 else 5 in
  let msgcall=first+2+msglen in
  let slice off n=MP_TAC(SPECL[`pk:int32`;`ek:byte list`;num off;num n;`s0:riscvstate`] RV32_DEC_CT_SLICE) THEN
       ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV NUM_LE_CONV) THEN
       REWRITE_TAC[] THEN DISCH_TAC in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  prove(stmt,bind "from" from THEN bind "frommsg" MLKEM_NATIVE_POLY_FROMMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES;ALL;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM(fun th->ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
      (CONJ(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN slice 0 (384*k) THEN slice (384*k) 32 THEN
    RV32_IMAGE_STEPS_TAC exec (1--(first-1)) THEN RV32_JALR_STEP_TAC exec
       (vsubst[num(layout("mlkem"^string_of_int(256*k)^"_polyvec_frombytes")),`off:num`] `word(pc+off):int32`) first THEN
    image first THEN RV32_RANDOM_CALL_TAC exec "from" [`read events s`;`read A0 s`;`pk:int32`;at `num_of_bytelist(mlkem_slice 0 pre ek)`;
      `pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] (first+1) THEN
    ABBREV_TAC(mk_eq(`seedword:int256`,mk_comb(at `read(memory :> bytes256(word_add pk (word pre)))`,st(first+1)))) THEN
    SUBGOAL_THEN(at `val(seedword:int256)=num_of_bytelist(mlkem_slice pre 32 ek)`) ASSUME_TAC THENL
     [EXPAND_TAC "seedword" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE];ALL_TAC] THEN
    MP_TAC(SPECL[mk_comb(`read events`,st(first+1));`pk:int32`;`sp:int32`;`seedword:int256`;`pc:num`] copy) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;NONOVERLAPPING_TAC];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(first+2)) THEN
    SUBGOAL_THEN(mk_eq(mk_comb(at `read(memory :> bytes(word_add sp (word rhooff),32))`,st(first+2)),
             at `num_of_bytelist(mlkem_slice pre 32 ek)`)) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RV32_KEYPAIR_SEED_VALUE] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec ((first+3)--(msgcall-1)) THEN RV32_JALR_STEP_TAC exec `word(pc+mlkem_poly_frommsg):int32` msgcall THEN
    image msgcall THEN RV32_RANDOM_CALL_TAC exec "frommsg" [`read events s`;`read A0 s`;`msg:int32`;`m:num`;`pc:num`;
                      `mc:num`;`mf:num`;`mr:num`;`read RA s`] (msgcall+1) THEN
    RULE_ASSUM_TAC(CONV_RULE norm) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN REPEAT CONJ_TAC THEN FIRST
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
          (SPECL[`ek:byte list`;num k;`i:num`] RV32_ENC_KEY_DIGIT)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->ASM_SIMP_TAC[GSYM th]) THEN NO_TAC;
      W(fun (_,w)->let _,b=dest_exists w in EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,
         `e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC; RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;
let RV32_INDCPA_ENC_DECODE = assuming_proofs (fun () -> map RV32_INDCPA_ENC_DECODE_RULE [2;3;4]);;
