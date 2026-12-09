(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_rows_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_mulcache_compute_spec.ml";;

(* The cache holds one coefficient per pair of the transformed secret.
   Only the sampled matrix (the first basemul input) has a 4096 bound. *)
let RV32_KEYPAIR_PRODUCTS_RULE k cache rows result =
  let start,finish,reg,live = match k with
    | 2 -> 0x8a34,0x8a84,`S11`,`read S4 s = word_add sp (word 4640)`
    | 3 -> 0xbde4,0xbe68,`S9`,`read S6 s = word_add sp (word 5408)`
    | 4 -> 0x34b8,0x3554,`S9`,`read S4 s = word_add sp (word 9248) /\
        read S5 s = word_add sp (word 11296) /\ read S6 s = word_add sp (word 13344)`
    | _ -> failwith "RV32_KEYPAIR_PRODUCTS_RULE" in
  let depth = 16*(k-1) and mat = 32+1792*k in
  let at = vsubst([mk_abs(`s:riscvstate`,live),`live:riscvstate->bool`;reg,`cp:(riscvstate,int32)component`;
    (if k=4 then `S7` else `S3`),`dp:(riscvstate,int32)component`] @
    map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`)) ["start",start;"finish",finish;"k",k;
      "n",256*k;"vsize",512*k;"cn",128*k;"sec",32+256*k;"pub",32+768*k;"depth",depth;"mat",mat;"total",depth+mat+512*k*k]) in
  let body = at `aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\
    nonoverlapping (word_sub sp (word depth),total) (word pc,libmlkem_size) /\
    (!r i. r<k /\ i<n ==> abs(ival(x r i:int16)) <= &4096) /\
    (!r j i. r<k /\ j<k /\ i<256 ==> ival(x r (256*j+i)) = mlkem_sample_ntt(APPEND rho [word j;word r]) i) /\
    (!j i. j<k /\ i<256 ==> (ival(y(256*j+i):int16) == sh j i) (mod &3329)) ==>
    ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
           read PC s = word(pc+start) /\ read SP s = sp /\ live s /\
           (!r. r<k ==> !i. i<n ==> read(memory :> bytes16(word_add sp (word(mat+vsize*r+2*i)))) s = x r i) /\
           (!i. i<n ==> read(memory :> bytes16(word_add sp (word(sec+2*i)))) s = y i) /\ read events s = e)
      (\s. read PC s = word(pc+finish) /\ read cp s = word_add sp (word 32) /\ read dp s = word_add sp (word pub) /\
           (!r p. r<k /\ p<128 ==>
             (ival(read(memory :> bytes16(word_add sp (word(pub+512*r+4*p)))) s) ==
                    &169*rv32_keypair_product k rho sh r (2*p)) (mod &3329) /\
             (ival(read(memory :> bytes16(word_add sp (word(pub+512*r+4*p+2)))) s) ==
                    &169*rv32_keypair_product k rho sh r (2*p+1)) (mod &3329)) /\
           (?es. read events s = APPEND es e /\ es = f sp pc /\
             memaccess_inbounds es [word_sub sp (word depth),depth;word_add sp (word mat),vsize*k;
              word_add sp (word sec),vsize;word_add sp (word 32),n;word(pc+rodata_mlk_zetas),256]
              [word_sub sp (word depth),depth;word_add sp (word pub),vsize;word_add sp (word 32),n]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [cp;dp] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word depth),depth);memory :> bytes(word_add sp (word pub),vsize);
                  memory :> bytes(word_add sp (word 32),n)])` in
  let claim = mk_exists(`f:int32->num->(32 address_uarch_event)list`,
    list_mk_forall([`e:(32 address_uarch_event)list`;`sp:int32`;`rho:byte list`;`sh:num->num->int`;
                    `x:num->num->int16`;`y:num->int16`;`pc:num`;`mc:num`;`mf:num`;`mr:num`],body)) in
  let sym = "mlkem" ^ string_of_int(256*k) and norm = RV32_KEYPAIR_LOCAL_NORM in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC (sym ^ "_indcpa_keypair_derand") in
  let bind lab th = X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  prove(rhs(concl(norm claim)),
    bind "cache" cache THEN bind "rows" rows THEN W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN
    RV32_KEYPAIR_LOCAL_CALL_TAC exec 1 5 (sym ^ "_polyvec_mulcache_compute") "cache"
      [`word_add sp (word 32):int32`;at `word_add sp (word sec):int32`;`y:num->int16`;
       `pc:num`;`mc:num`;`mf:num`;`mr:num`;`sp:int32`;`read RA s`] THEN
    RV32_KEYPAIR_GHOST_TAC "c" `word_add sp (word 32):int32` (128*k) `s6:riscvstate` THEN
    SUBGOAL_THEN (at `!j p. j<k /\ p<128 ==> (ival((c:num->int16)(128*j+p)) ==
            ival((y:num->int16)(256*j+2*p+1)) * &17 pow (2*bitreverse7 p+1)) (mod &3329)`) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`p:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN (at `128*j+p<cn`) ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> let row = MATCH_MP (SPEC `j:num` (check(free_in `mulcache` o concl) th))
            (ASSUME(at `j<k`)) in MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF;mulcache;INT_CONG_RREM]
            (MATCH_MP(SPEC `p:num` row)(ASSUME `p<128`))))) THEN
      ASM_SIMP_TAC[ARITH_RULE `256*j+2*p=2*(128*j+p)`;GSYM ADD_ASSOC]; ALL_TAC] THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s6:riscvstate` THEN
    REMOVE_THEN "rows" (MP_TAC o SPECL[`read events s6`;`sp:int32`;`x:num->num->int16`;`y:num->int16`;
                                       `c:num->int16`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI;NONOVERLAPPING_CLAUSES] THEN RISCV_BIGSTEP_TAC exec "s7" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    (if depth=16 then ALL_TAC else
       let offset = WORD_RULE(vsubst[mk_small_numeral depth,`d:num`;mk_small_numeral(depth-16),`n:num`]
         `word_sub sp (word 16):int32 = word_add (word_sub sp (word d)) (word n)`) in
       RULE_ASSUM_TAC(REWRITE_RULE[offset]) THEN REWRITE_TAC[offset]) THEN
    REPEAT CONJ_TAC THEN FIRST
     [MAP_EVERY X_GEN_TAC [`r:num`;`p:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC result THEN MAP_EVERY EXISTS_TAC [`(x:num->num->int16) r`;`y:num->int16`;`c:num->int16`] THEN
      ASM_SIMP_TAC[];
      RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_KEYPAIR_PRODUCTS_K2 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCTS_RULE 2
  MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL RV32_KEYPAIR_ROWS_K2 RV32_KEYPAIR_PRODUCT_K2);;

let RV32_KEYPAIR_PRODUCTS_K3 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCTS_RULE 3
  MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL RV32_KEYPAIR_ROWS_K3 RV32_KEYPAIR_PRODUCT_K3);;

let RV32_KEYPAIR_PRODUCTS_K4 = assuming_proofs (fun () -> RV32_KEYPAIR_PRODUCTS_RULE 4
  MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL RV32_KEYPAIR_ROWS_K4 RV32_KEYPAIR_PRODUCT_K4);;
