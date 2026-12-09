(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_ntt_cbd_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_mulcache_compute_spec.ml";;

let rv32_indcpa_enc_transform_rule k ntt cache =
  let start=match k with 2->0x8fac | 3->0xc2ac | 4->0x3c0c | _->fail() in
  let num=mk_small_numeral and sec=1568+1792*k in
  let at=vsubst[(if k=2 then `S6` else `S11`),`reg:(riscvstate,int32)component`;
     num start,`start:num`;num(start+48),`last:num`;num sec,`sec:num`;num k,`k:num`;
     num(512*k),`size:num`;num(256*k),`n:num`;num(sec+512*k+48),`total:num`;num(if k=2 then 3 else 2),`eta:num`] in
  let stmt=at `?f. !e sp sd pc mc mf mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
      nonoverlapping (word_sub sp (word 48),total) (word pc,libmlkem_size) ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s=word(pc+start) /\ read SP s=sp /\
            (!j i. j<k /\ i<256 ==>
                let v=ival(read(memory :> bytes16(word_add sp (word(sec+512*j+2*i)))) s) in
                (v == coeff i (mlkem_cbd eta (mlkem_prf eta sd (word j)))) (mod &3329) /\ abs v <= &8191) /\
            read events s=e)
       (\s. read PC s=word(pc+last) /\ read (reg:(riscvstate,int32)component) s=word_add sp (word 32) /\
            (?yh:num->int16.
              (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s=yh i) /\
              (!j i. j<k /\ i<256 ==> (ival(yh(256*j+i)) == mlkem_ntt (mlkem_cbd eta (mlkem_prf eta sd (word j))) i) (mod &3329) /\
                                           abs(ival(yh(256*j+i)))<= &23594) /\
              (!j p. j<k /\ p<128 ==> (ival(read(memory :> bytes16(word_add sp (word(32+256*j+2*p)))) s) ==
                         ival(yh(256*j+2*p+1)) * &17 pow (2*bitreverse7 p+1)) (mod &3329))) /\
            (?es. read events s=APPEND es e /\ es=f sp pc /\
               memaccess_inbounds es [word_sub sp (word 48),48;word_add sp (word sec),size;word_add sp (word 32),n;word(pc+rodata_mlk_zetas),256]
                                     [word_sub sp (word 48),48;word_add sp (word sec),size;word_add sp (word 32),n]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [reg:(riscvstate,int32)component] ,,
         MAYCHANGE [memory :> bytes(word_sub sp (word 48),48);memory :> bytes(word_add sp (word sec),size);memory :> bytes(word_add sp (word 32),n)])` in
  let sym="mlkem"^string_of_int(256*k) in let exec=MLKEM_RANDOM_WRAPPER_EXEC (sym^"_indcpa_enc") in
  let norm=REWRITE_CONV[LET_DEF;LET_END_DEF] THENC RV32_KEYPAIR_LOCAL_NORM in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let sec=at `word_add sp (word sec):int32` and args=[`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] in
  prove(rhs(concl(norm stmt)),bind "ntt" (CONV_RULE norm ntt) THEN bind "cache" cache THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    RV32_KEYPAIR_LOCAL_CALL_TAC exec 1 5 (sym^"_polyvec_ntt") "ntt" ([sec;at `eta:num`;`sd:byte list`;`0`] @ args) THEN
    RV32_KEYPAIR_GHOST_TAC "yh" sec (256*k) `s6:riscvstate` THEN
    SUBGOAL_THEN (at `!j i. j<k /\ i<256 ==> (ival((yh:num->int16)(256*j+i)) == mlkem_ntt (mlkem_cbd eta (mlkem_prf eta sd (word j))) i) (mod &3329) /\
                                                abs(ival(yh(256*j+i)))<= &23594`) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN(at `256*j+i<n`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`i:num`] o check(fun th->free_in `s6:riscvstate` (concl th) && free_in `mlkem_ntt` (concl th))) THEN
      ASM_SIMP_TAC[ARITH_RULE `512*j+2*i=2*(256*j+i)`;GSYM ADD_ASSOC];ALL_TAC] THEN
    RV32_KEYPAIR_LOCAL_CALL_TAC exec 7 13 (sym^"_polyvec_mulcache_compute") "cache"
       ([`word_add sp (word 32):int32`;sec;`yh:num->int16`] @ args) THEN
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC norm THEN ASM_REWRITE_TAC[] THEN
    (let offset=WORD_RULE `word_sub sp (word 16):int32=word_add (word_sub sp (word 48)) (word 32)` in RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN REWRITE_TAC[offset]) THEN
    REPEAT CONJ_TAC THEN FIRST
     [EXISTS_TAC `yh:num->int16` THEN ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`j:num`;`p:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th->let row=MATCH_MP (SPEC `j:num` (check(free_in `mulcache` o concl) th)) (ASSUME(at `j<k`)) in
        MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF;mulcache;INT_CONG_RREM] (MATCH_MP(SPEC `p:num` row)(ASSUME `p<128`))))) THEN
      CONV_TAC norm THEN SIMP_TAC[];RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_TRANSFORM_K2 = assuming_proofs (fun () -> rv32_indcpa_enc_transform_rule 2
  RV32_KEYPAIR_NTT_CBD_K2 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_TRANSFORM_K3 = assuming_proofs (fun () -> rv32_indcpa_enc_transform_rule 3
  RV32_KEYPAIR_NTT_CBD_K3 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_TRANSFORM_K4 = assuming_proofs (fun () -> rv32_indcpa_enc_transform_rule 4
  RV32_KEYPAIR_NTT_CBD_K4 MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
