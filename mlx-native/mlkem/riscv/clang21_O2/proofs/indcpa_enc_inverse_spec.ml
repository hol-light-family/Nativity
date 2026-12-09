(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_invntt_tomont_k4_spec.ml";;

let rv32_indcpa_enc_inverse_rule k vec =
  let start,finish=match k with 2->0x9060,0x907c | 3->0xc390,0xc3ac | 4->0x3d14,0x3d34 | _->fail() in
  let num=mk_small_numeral and v=1056+256*k in
  let at=vsubst(map(fun(x,y)->num y,mk_var(x,`:num`)) ["k",k;"n",256*k;"size",512*k;"u",v+512;"v",v;
          "total",64+v+512+512*k;"start",start;"finish",finish]) in
  let stmt=at `?f. !e sp (U0:num->int16) (V0:num->int16) pc mc mf mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size<=2 EXP 32 /\ aligned 16 sp /\
      nonoverlapping (word_sub sp (word 64),total) (word pc,libmlkem_size) ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s=word(pc+start) /\ read SP s=sp /\
            (!i. i<n ==> read(memory :> bytes16(word_add sp (word(u+2*i)))) s=U0 i) /\
            (!i. i<256 ==> read(memory :> bytes16(word_add sp (word(v+2*i)))) s=V0 i) /\ read events s=e)
       (\s. read PC s=word(pc+finish) /\
            (!j. j<k ==> !i. i<256 ==> let z=read(memory :> bytes16(word_add sp (word(u+512*j+2*i)))) s in
               (ival z == inverse_ntt (\n. ival(U0(256*j+n))) i) (mod &3329) /\ abs(ival z)<= &26624) /\
            (!i. i<256 ==> let z=read(memory :> bytes16(word_add sp (word(v+2*i)))) s in
               (ival z == inverse_ntt (\n. ival(V0 n)) i) (mod &3329) /\ abs(ival z)<= &26624) /\
            (?es. read events s=APPEND es e /\ es=f sp pc /\
              memaccess_inbounds es [word_sub sp (word 64),64;word_add sp (word u),size;word_add sp (word v),512;word(pc+rodata_mlk_zetas),256]
                                    [word_sub sp (word 64),64;word_add sp (word u),size;word_add sp (word v),512]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 64),64);
                     memory :> bytes(word_add sp (word u),size);memory :> bytes(word_add sp (word v),512)])` in
  let sym="mlkem"^string_of_int(256*k) in let exec=MLKEM_RANDOM_WRAPPER_EXEC (sym^"_indcpa_enc") in
  let norm=REWRITE_CONV[LET_DEF;LET_END_DEF;o_DEF] THENC RV32_KEYPAIR_LOCAL_NORM in
  let args=[`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] in
  let bind name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  prove(rhs(concl(norm stmt)),bind "vec" vec THEN bind "poly" MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    RV32_KEYPAIR_LOCAL_CALL_TAC exec 1 4 (sym^"_polyvec_invntt_tomont") "vec" ([at `word_add sp (word u):int32`;`U0:num->int16`] @ args) THEN
    RV32_KEYPAIR_LOCAL_CALL_TAC exec 6 ((finish-start)/4+1) "mlkem_poly_invntt_tomont" "poly"
       ([at `word_add sp (word v):int32`;`V0:num->int16`] @ args) THEN
    ENSURES_FINAL_STATE_TAC THEN RULE_ASSUM_TAC(CONV_RULE norm) THEN ASM_REWRITE_TAC[] THEN
    (let offset=WORD_RULE `word_sub sp (word 48):int32=word_add (word_sub sp (word 64)) (word 16)` in RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN REWRITE_TAC[offset]) THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_INVERSE_K2 = assuming_proofs (fun () -> rv32_indcpa_enc_inverse_rule 2
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_INVERSE_K3 = assuming_proofs (fun () -> rv32_indcpa_enc_inverse_rule 3
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_INDCPA_ENC_INVERSE_K4 = assuming_proofs (fun () -> rv32_indcpa_enc_inverse_rule 4
  MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
