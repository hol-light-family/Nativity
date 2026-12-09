(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_add_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k4_spec.ml";;

let RV32_KEYPAIR_ACCUMULATE_RULE k mont add red =
  let start,sites = match k with
   | 2 -> 0x8a84,[0x8a8c;0x8aa0;0x8aac;0x8ab8]
   | 3 -> 0xbe68,[0xbe74;0xbe8c;0xbe9c;0xbea8]
   | 4 -> 0x3554,[0x3560;0x357c;0x358c;0x3598]
   | _ -> failwith "RV32_KEYPAIR_ACCUMULATE_RULE" in
  let at = vsubst(map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["start",start;"finish",last sites+4;"sec",32+256*k;"pub",32+768*k;"err",32+1280*k;
     "n",256*k;"size",512*k;"total",48+1792*k]) in
  let claim = at `?f. !e sp (sh:num->int16) (p:num->int16) (eh:num->int16) pc mc mf mr.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_sub sp (word 16),total) (word pc,libmlkem_size) /\
    (!i. i<n ==> abs(ival(eh i)) <= &23594) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = sh i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(pub+2*i)))) s = p i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(err+2*i)))) s = eh i) /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\
          (!i. i<n ==> ival(read(memory :> bytes16(word_add sp (word(sec+2*i)))) s) = ival(sh i) rem &3329) /\
          (!i. i<n ==> ival(read(memory :> bytes16(word_add sp (word(pub+2*i)))) s) =
                       (&65536 * ival(p i) + ival(eh i)) rem &3329) /\
          (?es. read events s = APPEND es e /\ es = f sp pc /\
             memaccess_inbounds es [word_sub sp (word 16),16;word_add sp (word sec),size;word_add sp (word pub),size;
                                    word_add sp (word err),size]
                                   [word_sub sp (word 16),16;word_add sp (word sec),size;word_add sp (word pub),size]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);
              memory :> bytes(word_add sp (word sec),size);memory :> bytes(word_add sp (word pub),size)])` in
  let sym = "mlkem" ^ string_of_int(256*k) in let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let args = [`pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] in
  let sec = at `word_add sp (word sec):int32` and pub = at `word_add sp (word pub):int32`
  and err = at `word_add sp (word err):int32` in
  let bind lab th = X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let jump j = (el j sites-start)/4+j+1 in
  let call j op data = RV32_KEYPAIR_LOCAL_CALL_TAC exec (if j=0 then 1 else jump(j-1)+2) (jump j)
    (sym ^ "_polyvec_" ^ op) op (data @ args) in
  prove(claim,
    bind "tomont" mont THEN bind "add" add THEN bind "reduce" red THEN
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    call 0 "tomont" [pub;`p:num->int16`] THEN
    RV32_KEYPAIR_GHOST_TAC "M" pub (256*k) (mk_var("s" ^ string_of_int(jump 0+1),`:riscvstate`)) THEN
    SUBGOAL_THEN (at `!i. i<n ==> (ival((M:num->int16) i) == &65536 * ival((p:num->int16) i)) (mod &3329) /\
                                 abs(ival(M i)) <= &3328`) ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check(free_in `tomont_3329` o concl)) THEN
      ASM_SIMP_TAC[LET_DEF;LET_END_DEF;tomont_3329;o_THM;INT_CONG_RREM;INT_REDUCE_CONV `(&2:int) pow 16`]; ALL_TAC] THEN
    call 1 "add" [pub;err;`M:num->int16`;`eh:num->int16`] THEN
    call 2 "reduce" [pub;`\i. word_add ((M:num->int16) i) ((eh:num->int16) i)`] THEN
    call 3 "reduce" [sec;`sh:num->int16`] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[IVAL_WORD_ADD_SMALL;INT_REM_EQ] THEN
      MATCH_MP_TAC(INTEGER_RULE `(x:int == y) (mod q) ==> (x+e == y+e) (mod q)`) THEN ASM_SIMP_TAC[];
      RV32_KEYPAIR_LOCAL_TRACE_TAC; MONOTONE_MAYCHANGE_TAC]);;

let RV32_KEYPAIR_ACCUMULATE_K2_PROOF () = RV32_KEYPAIR_ACCUMULATE_RULE 2
  MLKEM_NATIVE_POLYVEC_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_ADD_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_KEYPAIR_ACCUMULATE_K2 = assuming_proofs RV32_KEYPAIR_ACCUMULATE_K2_PROOF;;

let RV32_KEYPAIR_ACCUMULATE_K3_PROOF () = RV32_KEYPAIR_ACCUMULATE_RULE 3
  MLKEM_NATIVE_POLYVEC_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_ADD_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_KEYPAIR_ACCUMULATE_K3 = assuming_proofs RV32_KEYPAIR_ACCUMULATE_K3_PROOF;;

let RV32_KEYPAIR_ACCUMULATE_K4_PROOF () = RV32_KEYPAIR_ACCUMULATE_RULE 4
  MLKEM_NATIVE_POLYVEC_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_ADD_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_KEYPAIR_ACCUMULATE_K4 = assuming_proofs RV32_KEYPAIR_ACCUMULATE_K4_PROOF;;
