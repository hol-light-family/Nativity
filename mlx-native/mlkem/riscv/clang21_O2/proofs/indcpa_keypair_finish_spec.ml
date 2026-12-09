(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_accumulate_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_pack_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_fips_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk_compare_spec.ml";;

let RV32_KEYPAIR_SECRET_REDUCED_STMT =
 `!x eta sigma i. (x == rv32_keypair_scoef eta sigma i) (mod &3329)
                   ==> x rem &3329 = rv32_keypair_scoef eta sigma i`;;

let RV32_KEYPAIR_SECRET_REDUCED = assume_spec RV32_KEYPAIR_SECRET_REDUCED_STMT;;

let RV32_INDCPA_KEYPAIR_FINISH_RULE ?(functional=false) k sum pack =
  let start,finish,eta,du,dv = match k with
  | 2 -> 0x8a84,0x8af8,3,10,4 | 3 -> 0xbe68,0xbeec,2,10,4
  | 4 -> 0x3554,0x35dc,2,11,5 | _ -> fail() in
  let rhooff = 96+1792*k+512*k*k in
  let at = vsubst(map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["start",start;"finish",finish;"sec",32+256*k;"pub",32+768*k;"err",32+1280*k;
     "k",k;"eta",eta;"du",du;"dv",dv;"n",256*k;"size",512*k;"pre",384*k;"pksize",384*k+32;
     "rhooff",rhooff;"total",rhooff+48]) in
  let claim = at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   ?f. !e sp pk sk (d:byte list) rho sigma (sh:num->int16) (p:num->int16) (eh:num->int16) pc mf mr.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
    PAIRWISE nonoverlapping [word_sub sp (word 16),total;pk,pksize;sk,pre] /\
    ALLPAIRS nonoverlapping [word_sub sp (word 16),total;pk,pksize;sk,pre] [word pc,libmlkem_size;ea,el] /\
    mlkem_g(APPEND d [word k]) = rho,sigma /\
    (!r j. r<k /\ j<k ==> mlkem_samplentt_terminates(APPEND rho [word j;word r])) /\
    (!i. i<n ==> (ival(sh i) == rv32_keypair_scoef eta sigma i) (mod &3329)) /\
    (!i. i<n ==> (ival(eh i) == rv32_keypair_ntt_noise eta sigma (k+i DIV 256) (i MOD 256)) (mod &3329)) /\
    (!i. i<n ==> abs(ival(eh i)) <= &23594) /\
    (!i. i<n ==> (ival(p i) == &169*rv32_keypair_product k rho (rv32_keypair_ntt_noise eta sigma)
                                         (i DIV 256) (i MOD 256)) (mod &3329)) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
          read PC s = word(pc+start) /\ read SP s = sp /\ read S1 s = pk /\ read S2 s = sk /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = sh i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(pub+2*i)))) s = p i) /\
          (!i. i<n ==> read(memory :> bytes16(word_add sp (word(err+2*i)))) s = eh i) /\
          read(memory :> bytes(word_add sp (word rhooff),32)) s = num_of_bytelist rho /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+finish) /\
          read(memory :> bytes(sk,pre)) s = num_of_bytelist(SND(kpke_keygen (k,eta,2,du,dv) d)) /\
          read(memory :> bytes(pk,pksize)) s = num_of_bytelist(FST(kpke_keygen (k,eta,2,du,dv) d)) /\
          read(memory :> bytes(word_add pk (word pre),32)) s = num_of_bytelist rho /\
          (?es. read events s = APPEND es e /\ es = f sp pk sk pc /\
             memaccess_inbounds es [word_sub sp (word 16),16;word_add sp (word sec),size;word_add sp (word pub),size;
                word_add sp (word err),size;pk,pksize;sk,pre;word_add sp (word rhooff),32;word(pc+got_memcpy),4;ea,el]
              [word_sub sp (word 16),16;word_add sp (word sec),size;word_add sp (word pub),size;pk,pksize;sk,pre]))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);
        memory :> bytes(word_add sp (word sec),size);memory :> bytes(word_add sp (word pub),size);
        memory :> bytes(pk,pksize);memory :> bytes(sk,pre)])` in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem" ^ string_of_int(256*k) ^ "_indcpa_keypair_derand") in
  let bind = RV32_KEYPAIR_BIND_BLOCK in
  let sfn = at `\i. iword(rv32_keypair_scoef eta sigma i):int16`
  and tfn = at `\i. iword(rv32_keypair_tcoef k eta rho sigma i):int16` in
  let aslist fn = list_mk_comb(`list_of_seq:(num->int16)->num->int16 list`,[fn;mk_small_numeral(256*k)]) in
  let bytes a fn tac =
    let th = CONV_RULE RV32_KEYPAIR_LOCAL_NORM (SPECL[a;mk_small_numeral(256*k);fn;`s1:riscvstate`] CHECKPK_BYTES16_LIST) in
    MP_TAC th THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IWORD_IVAL] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN tac; DISCH_TAC] in
  prove(rv32_keypair_block_stmt functional claim, REPEAT GEN_TAC THEN DISCH_THEN(fun lib -> bind "pack" (MATCH_MP(SPEC_ALL pack) lib)) THEN
    bind "sum" sum THEN RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPECL(map at [`k:num`;`eta:num`;`2`;`du:num`;`dv:num`;
                                    `d:byte list`;`rho:byte list`;`sigma:byte list`]) RV32_KEYPAIR_PACKED)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                      MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    REMOVE_THEN "sum" (MP_TAC o RV32_KEYPAIR_BLOCK_SPEC `s0:riscvstate` [`sp:int32`;`sh:num->int16`;`p:num->int16`;
                                      `eh:num->int16`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC] THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    bytes (at `word_add sp (word sec):int32`) sfn (MATCH_MP_TAC RV32_KEYPAIR_SECRET_REDUCED THEN ASM_SIMP_TAC[]) THEN
    bytes (at `word_add sp (word pub):int32`) tfn
     (REWRITE_TAC[rv32_keypair_tcoef] THEN MATCH_MP_TAC RV32_KEYPAIR_REDUCED_SUM THEN ASM_SIMP_TAC[]) THEN
    REMOVE_THEN "pack" (MP_TAC o RV32_KEYPAIR_BLOCK_SPEC `s1:riscvstate` [`sp:int32`;`pk:int32`;`sk:int32`;aslist sfn;aslist tfn;
                                      `num_of_bytelist rho`;`pc:num`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN FIRST [RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_FINISH_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_FINISH_RULE 2 RV32_KEYPAIR_ACCUMULATE_K2 RV32_INDCPA_KEYPAIR_PACK_K2);;
let RV32_INDCPA_KEYPAIR_FINISH_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_FINISH_RULE 3 RV32_KEYPAIR_ACCUMULATE_K3 RV32_INDCPA_KEYPAIR_PACK_K3);;
let RV32_INDCPA_KEYPAIR_FINISH_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_FINISH_RULE 4 RV32_KEYPAIR_ACCUMULATE_K4 RV32_INDCPA_KEYPAIR_PACK_K4);;
