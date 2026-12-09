(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* This ELF imports memcpy for the stored tr, rho and matrix expansion.
   The external randombytes address occurs only in the loader layout. *)
let mldsa_pk_from_sk_public_statements k l eta unpack p entry depth =
  let n=mk_small_numeral in
  let at=vsubst[n k,`k:num`;n l,`l:num`;n eta,`eta:num`;unpack,`u:(num->byte)->num->int32`;n p,`p:num`;
    n entry,`entry:num`;n depth,`depth:num`;n(32+320*k),`pklen:num`;n(128+(k+l)*p+416*k),`sklen:num`] in
  let full=at `!mc mf mr ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    ?f_events. !e pk sk skb pc stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
     mld_matrix_terminates k l (mld_sk_rho skb) /\ nonoverlapping (pk,pklen) (word_sub stackpointer (word depth),depth) /\
     ALLPAIRS nonoverlapping [pk,pklen;word_sub stackpointer (word depth),depth] [sk,sklen;word pc,libmldsa_size;ea,el] ==>
     ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
           read PC s=word(pc+entry) /\ read SP s=stackpointer /\ read RA s=ra /\ C_ARGUMENTS [pk;sk] s /\
           read(memory :> bytes(ea,el)) s=ev /\ (!j. j<sklen ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) /\ read events s=e)
      (\s. read PC s=ra /\ C_RETURN s=(if mld_pk_from_sk_valid k l eta u p skb then word 0 else word 0xfffffff9) /\
           (!j. j<pklen ==> read(memory :> bytes8(word_add pk (word j))) s=
               (if mld_pk_from_sk_valid k l eta u p skb then mld_pk_from_sk_pk l u p skb j else word 0)) /\
           (?e2. read events s=APPEND e2 e /\ e2=f_events pk sk (mld_sk_rho skb) (mld_pk_from_sk_valid k l eta u p skb)
              pc (word_sub stackpointer (word depth):int32) ra /\
             memaccess_inbounds e2 [sk,sklen;pk,pklen;word_sub stackpointer (word depth),depth;
               word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
               [pk,pklen;word_sub stackpointer (word depth),depth]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(pk,pklen);memory :> bytes(word_sub stackpointer (word depth),depth)])` in
  let vars,stmt=strip_forall full in let ext,b=dest_imp stmt in let f,fy=dest_exists b in
  let args,rest=strip_forall fy in let guard,run=dest_imp rest in let ens,parts=strip_comb run in
  let s,pre=dest_abs(el 1 parts) and _,post=dest_abs(el 2 parts) in
  let cs=conjuncts post in
  let make safe=
    let pre'=if safe then pre else list_mk_conj(butlast(conjuncts pre)) in
    let post'=list_mk_conj(if safe then [hd cs;last cs] else butlast cs) in
    let t=list_mk_forall((if safe then args else tl args),mk_imp(guard,list_mk_comb(ens,[hd parts;mk_abs(s,pre');mk_abs(s,post');el 3 parts]))) in
    list_mk_forall(vars,mk_imp(ext,if safe then mk_exists(f,t) else t)) in
  let ()=if frees full<>[] || type_vars_in_term full<>[] then failwith "open pk_from_sk public statement" in
  full,make false,make true;;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_public_projection.ml";;

let MLDSA_PK_FROM_SK_ZERO_BYTE_STMT =
 `!pk n s:riscvstate. read(memory :> bytes(pk,n)) s=0 ==>
   !j. j<n ==> read(memory :> bytes8(word_add pk (word j))) s=word 0`;;

let MLDSA_PK_FROM_SK_ZERO_BYTE = assume_spec MLDSA_PK_FROM_SK_ZERO_BYTE_STMT;;

let MLDSA_PK_FROM_SK_RESULT_BYTES_STMT =
 `!pk n f ok s:riscvstate. read(memory :> bytes(pk,n)) s=(if ok then num_of_bytelist(list_of_seq f n) else 0)
    ==> !j. j<n ==> read(memory :> bytes8(word_add pk (word j))) s=(if ok then f j else word 0)`;;

let MLDSA_PK_FROM_SK_RESULT_BYTES = assume_spec MLDSA_PK_FROM_SK_RESULT_BYTES_STMT;;

let mldsa_pk_from_sk_full_tac run valid depth =
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->
    let th=REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM] (MATCH_MP(SPEC_ALL run) h) in
    let trace,body=dest_exists(concl th) in
    let args,_=strip_forall body in
    let argframe=vsubst[mk_small_numeral depth,`depth:num`] `word_add frame (word depth):int32` in
    let fixed,_=chop_list 5 args in
    let trace'=list_mk_abs(fixed@[`frame:int32`;el 6 args],list_mk_comb(trace,fixed@[argframe;el 6 args])) in
    X_CHOOSE_THEN trace (LABEL_TAC "run") th THEN EXISTS_TAC trace') THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REMOVE_THEN "run" (MP_TAC o SPECL[`pk:int32`;`sk:int32`;`mld_sk_rho skb`;valid;
    `pc:num`;`stackpointer:int32`;`ra:int32`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`e:(32 address_uarch_event)list`;`skb:num->byte`;`mr:int32`]) THEN
  ASM_REWRITE_TAC[WORD_SUB_ADD] THEN DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN SIMP_TAC[] THEN
  X_GEN_TAC `s:riscvstate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLDSA_PK_FROM_SK_RESULT_BYTES THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[WORD_RULE `word_add (word_sub x n) n:int32=x`] THEN ASM_MESON_TAC[]];;
