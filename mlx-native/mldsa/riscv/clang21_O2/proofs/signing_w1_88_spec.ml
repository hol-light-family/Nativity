(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_packing.ml";;

needs "lib/riscv/image_lift.ml";;

needs "riscv/proofs/consttime.ml";;

let mldsa_signing_w1_88_pack_iter = new_definition
 `mldsa_signing_w1_88_pack_iter (d:int32) a pc i =
   let ld = \j. EventLoad(word_add a (word(4*(4*i+j))),4) in
   let st = \j. EventStore(word_add d (word(3*i+j)),1) in
   [EventJump(word(pc+0x7d28),word(if i+1<64 then pc+0x7cd0 else pc+0x7d2c),(i+1<64));
    st 2;ld 3;st 2;ld 2;st 1;ld 2;st 1;ld 1;st 0;ld 1;st 0;ld 0]`;;

let mldsa_signing_w1_88_unpack_iter = new_definition
 `mldsa_signing_w1_88_unpack_iter (d:int32) a pc i =
   let ld = \j. EventLoad(word_add a (word(3*i+j)),1) in
   let st = \j. EventStore(word_add d (word(4*(4*i+j))),4) in
   [EventJump(word(pc+0x7dc0),word(if i+1<64 then pc+0x7d68 else pc+0x7dc4),(i+1<64));
    st 3;ld 2;st 2;ld 2;ld 1;st 1;ld 1;ld 0;st 0;ld 0]`;;

(* Both loops advance a 16-byte word pointer and a three-byte packed
   pointer. Clang repeats loads and some stores in the encoder. *)
let mldsa_signing_w1_88 pack =
  let entry,ret,model,events,size,count,srcsize,srccount,lanes,src_lanes,ty =
    if pack then layout "mldsa_polyw1_pack_88",0x7d2c,mld_polyw1_pack_88,
      mldsa_signing_w1_88_pack_iter,192,192,1024,256,3,4,`:int32`
    else layout "mldsa_polyw1_unpack_88",0x7dc4,mld_polyw1_unpack_88,
      mldsa_signing_w1_88_unpack_iter,1024,256,192,192,4,3,`:byte` in
  let exec=MLDSA_SIGNING_EXEC (if pack then "sign_w1_pack_88" else "sign_w1_unpack_88") (entry,ret+4) in
  let n=mk_small_numeral and inp=mk_var("x",mk_fun_ty `:num` ty) in
  let sub=vsubst[n entry,`entry:num`;n(entry+12),`head:num`;n ret,`ret:num`;n size,`size:num`;n srcsize,`srcsize:num`;
    fst(strip_comb(lhs(concl(SPEC_ALL events)))),`iter:int32->int32->num->num->(32 address_uarch_event)list`] in
  let read args p j = if args then "read(memory :> bytes32(word_add "^p^" (word(4*("^j^"))))) s"
                       else "read(memory :> bytes8(word_add "^p^" (word("^j^")))) s" in
  let write j = read (not pack) "d" j and load j = read pack "a" j in
  let modname = name_of(fst(strip_comb(lhs(concl(SPEC_ALL model))))) in
  let out j = write j ^ " = "^modname^" x ("^j^")" in
  let src = Printf.sprintf "(!j. j<%d ==> %s = x j)" srccount (load "j") in
  let regs = if pack then "read A2 s=word_add a (word(16*i+8)) /\\ read A0 s=word_add d (word(3*i+2)) /\\ read A1 s=word_add a (word 1032)"
             else "read A2 s=word_add d (word(16*i+8)) /\\ read A1 s=word_add a (word(3*i+2)) /\\ read A0 s=word_add d (word 1032)" in
  let stmt = sub(parse_term(Printf.sprintf
   "?trace. !e d a x pc ra cp ms rb. aligned 4096 (word pc:int32) /\\ pc+libmldsa_size<=2 EXP 32 /\\ aligned 4 %s /\\ aligned 4 ra /\\
    nonoverlapping (d,size) (a,srcsize) /\\ nonoverlapping (d,size) (word pc,libmldsa_size) ==> ensures riscv
    (\\s. ALL (\\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\\ read PC s=word(pc+entry) /\\
         read RA s=ra /\\ C_ARGUMENTS [d;a] s /\\ %s /\\ read events s=e)
    (\\s. read PC s=ra /\\ (!j. j<%d ==> %s) /\\ read events s=APPEND (trace d a pc ra) e /\\
         memaccess_inbounds (trace d a pc ra) [a,srcsize;d,size] [d,size])
    (MAYCHANGE [PC;A0;A1;A2;A3;A4] ,, MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(d,size)])"
   (if pack then "a" else "d") src count (out "j"))) in
  let inv = sub(parse_term(Printf.sprintf
    "\\i s. read RA s=ra /\\ %s /\\ %s /\\ (!j. j<%d*i ==> %s) /\\ read events s = APPEND (ENUMERATEL i (iter d a (pc:num))) e" regs src lanes (out "j"))) in
  let bounds=prove(sub `!n (d:int32) (a:int32) (pc:num). n<=64 ==> memaccess_inbounds (ENUMERATEL n (iter d a pc)) [a,srcsize;d,size] [d,size]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[events;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let branch=prove(`!p:int32 i. i<64 ==> (~(word_add (word_add p (word(16*i+8))) (word 16)=word_add p (word 1032)) <=> i+1<64)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<64 ==> (16*i+8)+16<4294967296`] THEN ASM_ARITH_TAC) in
  let bind j=vsubst[n lanes,`step:num`;n j,`j:num`] in
  let idx j=rhs(concl(REWRITE_CONV[ADD_CLAUSES](bind j `step*i+j`))) in
  let all=0--(lanes-1) in
  let prefix=prove(mk_iff(bind 0 `!j. j<step*(i+1) ==> P j`,
    list_mk_conj(bind 0 `!j. j<step*i ==> P j` :: map (fun j->mk_comb(`P:num->bool`,idx j)) all)),
    EQ_TAC THEN STRIP_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN SUBGOAL_THEN(list_mk_disj(vsubst[n lanes,`step:num`] `j<step*i` :: map (fun k->mk_eq(`j:num`,idx k)) all)) MP_TAC THENL
       [ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]) in
  let divmod=prove(bind 0 `!k. k<step ==> (step*i+k) DIV step=i /\ (step*i+k) MOD step=k`,
    REPEAT STRIP_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k:num`;MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  let divmods=map (fun k->REWRITE_RULE[ADD_CLAUSES] (MP (SPEC(n k) divmod) (EQT_ELIM(NUM_LT_CONV(bind k `j<step`))))) all in
  let address words p j =
    let stride,center,scale=if words then 16,8,4 else 3,2,1 in
    let v=scale*j-center in
    let subst=vsubst[p,`p:int32`;n stride,`stride:num`;n center,`ctr:num`;n(if v<0 then 4294967296+v else v),`off:num`;n j,`j:num`] in
    let pre=subst `word_add (word_add p (word(stride*i+ctr))) (word off):int32` in
    let post=subst(if words && not pack then `word_add p (word(16*i+4*j)):int32`
                   else if words then `word_add p (word(4*(4*i+j))):int32` else `word_add p (word(3*i+j)):int32`) in
    let post=rhs(concl(REWRITE_CONV[ADD_CLAUSES] (rhs(concl(DEPTH_CONV NUM_MULT_CONV post))))) in
    let neg=if v<0 then [GSYM(WORD_REDUCE_CONV(mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(-v)))))] else [] in
    let th=prove(mk_eq(pre,post),REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [th;REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th;
     (if v=0 then REWRITE_RULE[WORD_ADD_0] th else REFL post)] in
  let addrs=flat(map (address pack `a:int32`) (0--(src_lanes-1)) @ map (address (not pack) `d:int32`) all) in
  let stride=ARITH_RULE `4*(4*i+j)=16*i+4*j` in
  let offsets=map (fun j->REWRITE_RULE[ADD_CLAUSES] (CONV_RULE(DEPTH_CONV NUM_MULT_CONV) (INST[n j,`j:num`] stride))) (0--3) in
  let addrs=if pack then map (REWRITE_RULE[GSYM (ARITH_RULE `4*(4*i+2)=16*i+8`)]) addrs @ addrs else offsets @ addrs in

  let loads = if pack then [1,(`A3`,0);3,(`A4`,1);7,(`A3`,1);10,(`A4`,2);14,(`A3`,2);17,(`A4`,3)]
              else [1,(`A3`,0);4,(`A3`,0);5,(`A4`,1);11,(`A3`,1);12,(`A4`,2);18,(`A3`,2)] in
  let step j =
    let name="s" ^ string_of_int j in
    (if can (assoc j) loads then
       let reg,k=assoc j loads in
       let x=mk_comb(inp,vsubst[n src_lanes,`g:num`;n k,`k:num`] `g*i+k`) in
       let expected=if pack then x else mk_comb(`word_zx:byte->int32`,x) in
       let value=mk_eq(list_mk_icomb "read" [reg;mk_var(name,`:riscvstate`)],expected) in
       RISCV_VERBOSE_STEP_TAC exec name THEN SUBGOAL_THEN value ASSUME_TAC THENL
        [ASM_REWRITE_TAC(ADD_CLAUSES::addrs);ALL_TAC] THEN DISCARD_OLDSTATE_TAC name
     else RV32_IMAGE_STEPS_TAC exec [j]) THEN RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addrs)) in
  let trace=sub `\(d:int32) (a:int32) pc (ra:int32). CONS (EventJump(word(pc+ret),ra,T)) (ENUMERATEL 64 (iter d a pc))` in
  prove(stmt,EXISTS_TAC trace THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    W(fun (_,g) -> let s,pre=dest_abs(el 1(snd(strip_comb g))) in
      let load=`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` in
      MATCH_MP_TAC(ISPEC(mk_abs(s,mk_conj(load,rand pre))) ENSURES_PRECONDITION_THM)) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    ENSURES_WHILE_UP2_TAC `64` (sub `pc+head`) (sub `pc+ret`) inv THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--3) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun j -> let sub=vsubst[n j,`j:num`;(if pack then `a:int32` else `d:int32`),`p:int32`] in
        SUBGOAL_THEN (sub `aligned 4 (word_add p (word(4*(4*i+j))):int32)`) ASSUME_TAC THENL
          [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC]) (0--3) THEN
      MAP_EVERY (fun j -> let ix=Printf.sprintf "%d*i+%d" src_lanes j in
        let fact=vsubst[`s0:riscvstate`,`s:riscvstate`] (parse_term(load ix ^ " = (x:num->"^(if pack then "int32" else "byte")^")("^ix^")")) in
        SUBGOAL_THEN fact ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE(parse_term(Printf.sprintf "i<64 ==> %s<%d" ix srccount))];ALL_TAC]) (0--(src_lanes-1)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addrs)) THEN
      MAP_EVERY step (1--((ret-entry-12)/4)) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `4*(4*i+2)=16*i+8`] THEN
      ASM_SIMP_TAC[branch] THEN REPEAT CONJ_TAC THEN
      TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY(REWRITE_TAC addrs THEN REWRITE_TAC[ENUMERATEL_ADD1;events;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC] THEN
          REWRITE_TAC((if pack then [] else offsets) @ [ARITH_RULE `4*(4*i+2)=16*i+8`;ADD_CLAUSES]) THEN ASM_SIMP_TAC[branch] THEN
          COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      (GEN_REWRITE_TAC I [prefix] ORELSE W(fun (_,w)->failwith(string_of_term w))) THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[model] THEN
      SIMP_TAC(divmods @ [ARITH]) THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC(ADD_CLAUSES::addrs) THEN REPEAT CONJ_TAC THEN W(fun (_,w) ->
        let xs=setify(find_terms(fun t->is_comb t && rator t=inp) w) in
        let vs=map(fun t->genvar(type_of t)) xs in
        if exists (fun t->is_const t && name_of t="read") (find_terms is_const w) then failwith(string_of_term w) else
        ACCEPT_TAC(INST(zip xs vs) (BITBLAST_RULE(subst(zip vs xs) w))));
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_MULT_CONV)) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
      CONJ_TAC THENL [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC bounds THEN ARITH_TAC]]);;

let MLDSA_NATIVE_POLYW1_PACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_w1_88 true);;

let MLDSA_NATIVE_POLYW1_UNPACK_88_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_w1_88 false);;
