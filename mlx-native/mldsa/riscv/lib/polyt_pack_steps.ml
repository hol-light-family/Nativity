(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/steps.ml";;
needs "lib/riscv/image_lift.ml";;
needs "riscv/proofs/consttime.ml";;
needs "mldsa/riscv/lib/mldsa_native.ml";;
needs "mldsa/model/mldsa_native_packing.ml";;

(* Index and address identities for the 5- and 13-byte packer groups.
   The RV32 load/store offsets are signed displacements from their
   respective group's centered input and output pointers. *)
let mldsa_rv32_pack_indices n =
  let num=mk_small_numeral and base=mk_binop `(*):num->num->num` (mk_small_numeral n) `i:num` in
  let index j=if j=0 then base else mk_binop `(+):num->num->num` base (num j) in
  let p=`P:num->bool` in
  let split=prove(vsubst[num n,`n:num`;list_mk_conj(map(fun j->mk_comb(p,index j))(0--(n-1))),`block:bool`]
    `(!j. j<n*(i+1) ==> P j) <=> (!j. j<n*i ==> P j) /\ block`,
    EQ_TAC THEN STRIP_TAC THENL [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN(list_mk_disj(mk_binop `(<):num->num->bool` `j:num` base::map(fun j->mk_eq(`j:num`,index j))(0--(n-1)))) MP_TAC THENL
       [ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]) in
  let divmod=prove(vsubst[num n,`n:num`] `!j. j<n ==> (n*i+j) DIV n=i /\ (n*i+j) MOD n=j`,
    REPEAT STRIP_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num`;
                            MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  split,end_itlist CONJ(map(fun j->REWRITE_RULE[ADD_CLAUSES](MATCH_MP(SPEC(num j)divmod)
    (prove(mk_binop `(<):num->num->bool` (num j)(num n),CONV_TAC NUM_REDUCE_CONV))))(0--(n-1)));;

let mldsa_rv32_pack_offsets pointer count scale center =
  let num=mk_small_numeral in
  flat(map(fun j->let displacement=scale*j-center in
    let signed=if displacement<0 then 4294967296+displacement else displacement in
    let bind=vsubst[pointer,`p:int32`;num count,`count:num`;num scale,`scale:num`;
      num j,`j:num`;num center,`center:num`;num signed,`disp:num`;num(count*scale),`step:num`] in
    let rhs=bind `word_add p (word(scale*(count*i+j))):int32` in
    let neg=if displacement<0 then [GSYM(WORD_REDUCE_CONV(mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,num(-displacement)))))] else [] in
    let equality lhs=REWRITE_RULE[MULT_CLAUSES;ADD_CLAUSES](prove(mk_eq(bind lhs,rhs),
      REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE)) in
    [equality `word_add (word_add p (word(step*i+center))) (word disp):int32`;
     equality `word_add p (word((step*i+center)+disp)):int32`] @
    (if displacement=0 then [equality `word_add p (word(step*i+center)):int32`] else []))(0--(count-1)));;

let MLDSA_POLYT_PACK_BYTE_TAC = W(fun(_,w)->
  if not(is_eq w && type_of(lhs w)=`:byte`) then failwith ("unexpected packing goal: "^string_of_term w) else
  let xs=setify(find_terms(fun t->is_comb t && rator t=`x:num->int32`)w) in
  let vs=map(fun t->genvar(type_of t))xs in
  ACCEPT_TAC(INST(zip xs vs)(BITBLAST_RULE(subst(zip vs xs)w))));;

(* Turn the exact event list into a public trace witness, retaining the
   code-slice precondition and the packer's original register frame. *)
let mldsa_polyt_pack_slice_full leaf bounds frame len rounds =
  let n = mk_small_numeral and e = `e:(32 address_uarch_event)list` in
  let leaf = REWRITE_RULE[LET_DEF;LET_END_DEF] leaf in
  let vs,core = strip_forall(concl leaf) in
  let cond,run = dest_imp core in
  let ensures,args = strip_comb run in
  let s,post = dest_abs(el 2 args) in
  let event = last(conjuncts post) in
  let trace = `trace:int32->int32->num->int32->int32->(32 address_uarch_event)list` in
  let public_args = [`d:int32`;`a:int32`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let actual = vsubst[`[]:(32 address_uarch_event)list`,e] (rhs event) in
  let bounded = vsubst[n frame,`frame:num`;n len,`len:num`;
                       list_mk_comb(trace,public_args),`ev:(32 address_uarch_event)list`]
   `?e2. read events s = APPEND e2 e /\ e2 = ev /\
         memaccess_inbounds e2 [a,1024;d,len;word_sub stackpointer (word frame),frame]
                               [d,len;word_sub stackpointer (word frame),frame]` in
  let stmt = mk_exists(trace,list_mk_forall(vs,mk_imp(cond,
    list_mk_comb(ensures,[hd args;el 1 args;mk_abs(s,subst[bounded,event] post);el 3 args])))) in
  prove(stmt, EXISTS_TAC(list_mk_abs(public_args,actual)) THEN BETA_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (el 2 args) THEN CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[leaf]] THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC actual THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN
    ASSUME_TAC (MATCH_MP (SPECL [n rounds;`d:int32`;`a:int32`;`pc:num`] bounds)
                         (SPEC (n rounds) LE_REFL)) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

(* Check the complete slice against the target executable segment. The
   image contract uses the target's bias, import parameters, and extent. *)
let mldsa_polyt_pack_image_full leaf mc image_def load1 segment_va entry extent =
  let size = length(dest_list(rhs(concl mc))) in
  let segment_code = RISCV_SEGMENT_CODE_RULE load1 segment_va mc (entry,entry + size) in
  let image_segment = RISCV_EXECUTABLE_LOADED_RULE image_def load1 segment_va in
  let s = `s:riscvstate` and pc = `pc:num` in
  let imports = [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] in
  let code = GENL (s::pc::imports)
    (IMP_TRANS (SPECL (s::pc::imports) image_segment) (SPECL [s;pc] segment_code)) in
  let loaded,local_code = dest_imp(concl(SPECL (s::pc::imports) code)) in
  let image = rand loaded in
  let trace,body = dest_exists(concl leaf) in
  let vs,core = strip_forall body in
  let relocated = rand(lhand local_code) in
  let cond,run = dest_imp(vsubst[relocated,pc] core) in
  let ens,args = strip_comb run in
  let state,pre = dest_abs(el 1 args) in
  let post = subst[pc,relocated] (el 2 args) in
  let extent = mk_small_numeral extent in
  let whole_image = mk_pair(`word pc:int32`,extent) in
  let slice_region = mk_pair(lhand local_code,mk_small_numeral size) in
  let domain = vsubst[extent,`extent:num`]
    `aligned 4096 (word pc:int32) /\ pc+extent<=2 EXP 32` in
  let domain = mk_conj(domain,subst[whole_image,slice_region]
    (list_mk_conj(tl(conjuncts cond)))) in
  let pre = subst[vsubst[state,s] image,vsubst[state,s] local_code] pre in
  let stmt = mk_exists(trace,list_mk_forall(vs@imports,mk_imp(domain,
    list_mk_comb(ens,[hd args;mk_abs(state,pre);post;el 3 args])))) in
  let precondition = ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_PRECONDITION_THM in
  prove(stmt, X_CHOOSE_THEN trace (fun th ->
    EXISTS_TAC (list_mk_abs([`d:int32`;`a:int32`;pc;`stackpointer:int32`;`ra:int32`],
      list_mk_comb(trace,[`d:int32`;`a:int32`;relocated;`stackpointer:int32`;`ra:int32`]))) THEN
    BETA_TAC THEN REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT STRIP_TAC THEN
    MP_TAC (INST [relocated,pc] (SPEC_ALL th)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
       (REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC));
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP precondition) THEN
      X_GEN_TAC s THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL (s::pc::imports) code) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]]) leaf);;
