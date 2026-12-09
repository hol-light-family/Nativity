(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_spec.ml";;
needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_2_spec.ml";;

(* The first store writes the last byte of a packed group. The
   remaining stores write the low bytes in increasing address order. *)
let mldsa_sign_packz_iter = new_definition
 `mldsa_sign_packz_iter group width rounds entry branch (d:int32) a pc i =
    CONS (EventJump(word(pc+branch),word(if i+1<rounds then pc+(entry+20) else pc+(branch+4)),(i+1<rounds)))
    (APPEND (MAP (\j. EventStore(word_add d (word(width*i+j)),1))
                 (if width=9 then [7;6;5;4;3;2;1;0;8] else [3;2;1;0;4]))
            (MAP (\j. EventLoad(word_add a (word(4*(group*i+j))),4))
                 (if group=4 then [3;2;1;0] else [1;0])))`;;

let mldsa_sign_packz level entry group width rounds size bound model =
  let n = mk_small_numeral in
  let input_stride = 4*group and input_center = 2*group and center = width/2 in
  let len = width*rounds and branch = entry+size-32 in
  let exec = MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_polyz_pack") (entry,entry+size) in
  let sub = vsubst[n entry,`entry:num`;n branch,`branch:num`;n(entry+size-4),`ret:num`;n group,`group:num`;
    n width,`width:num`;n rounds,`rounds:num`;n len,`len:num`;n bound,`g1:num`;n input_stride,`stride:num`;
    n input_center,`center:num`;n center,`mid:num`;n(1024+input_center),`endoff:num`;
    fst(strip_comb(lhs(concl(SPEC_ALL model)))),`packz:(num->int32)->num->byte`] in
  let bounds = prove(sub `!n d a pc. n<=rounds ==> memaccess_inbounds
    (ENUMERATEL n (mldsa_sign_packz_iter group width rounds entry branch d a pc))
    [a,1024;d,len] [d,len]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[mldsa_sign_packz_iter;ARITH;MAP;APPEND] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let lanes = 0--(width-1) in
  let index j = rhs(concl(REWRITE_CONV[ADD_CLAUSES] (sub(vsubst[n j,`j:num`] `width*i+j`)))) in
  let known = list_mk_conj(mk_forall(`j:num`,sub `j<width*i ==> P j`)::map (fun j -> mk_comb(`P:num->bool`,index j)) lanes) in
  let newbyte = list_mk_disj(sub `j<width*i`::map (fun j -> mk_eq(`j:num`,index j)) lanes) in
  let prefix = prove(mk_iff(sub `!j. j<width*(i+1) ==> P j`,known),
    EQ_TAC THEN STRIP_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN SUBGOAL_THEN newbyte MP_TAC THENL
       [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]) in
  let divmod =
    let th = prove(sub `!j. j<width ==> (width*i+j) DIV width=i /\ (width*i+j) MOD width=j`,
      REPEAT STRIP_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num`;
                              MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
    end_itlist CONJ (map (fun j -> REWRITE_RULE[ADD_CLAUSES] (MP (SPEC(n j) th)
      (prove(mk_binop `(<):num->num->bool` (n j) (n width),CONV_TAC NUM_REDUCE_CONV)))) lanes) in
  let centered = CONV_RULE (DEPTH_CONV NUM_DIV_CONV) (ARITH_RULE(sub `4*(group*i+group DIV 2)=stride*i+center`)) in
  let loop = prove(sub `!a:int32 i. i<rounds ==>
    (~(word_add (word_add a (word(stride*i+center))) (word stride) = word_add a (word endoff)) <=> i+1<rounds)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT;ARITH_RULE(sub `i<rounds ==> (stride*i+center)+stride<4294967296`)] THEN ASM_ARITH_TAC) in
  let addresses p step center scale j =
    let off = scale*j-center in
    let tag = if p = `a:int32` then sub `4*(group*i+j)` else sub `width*i+j` in
    let post = vsubst[p,`p:int32`;vsubst[n j,`j:num`] tag,`idx:num`] `word_add p (word idx):int32` in
    let pre = vsubst[p,`p:int32`;n step,`step:num`;n center,`ctr:num`;n(if off<0 then 4294967296+off else off),`off:num`] in
    let neg = if off<0 then [GSYM(WORD_REDUCE_CONV(mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(-off)))))] else [] in
    let eq tm = prove(mk_eq(pre tm,post),REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [eq `word_add (word_add p (word(step*i+ctr))) (word off):int32`;
     eq `word_add p (word((step*i+ctr)+off)):int32`;
     (if off=0 then eq `word_add p (word(step*i+ctr)):int32` else REFL post)] in
  let addrs = flat(map (addresses `a:int32` input_stride input_center 4) (0--(group-1)) @
                   map (addresses `d:int32` width center 1) lanes) in
  let addrs = map (REWRITE_RULE[GSYM centered]) addrs @ addrs in
  let inst k tm = sub(vsubst[n k,`j:num`] tm) in
  let stmt = sub `!e d a x pc stackpointer ra. aligned 4 (word pc:int32) /\ aligned 4 a /\ aligned 4 stackpointer /\ aligned 4 ra /\
     nonoverlapping (d,len) (word_sub stackpointer (word 16),16) /\
     ALLPAIRS nonoverlapping [d,len;word_sub stackpointer (word 16),16] [a,1024;word pc,libmldsa_size]
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
            (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\ read events s = e)
       (\s. read PC s = ra /\ read SP s = stackpointer /\
            (!j. j<len ==> read(memory :> bytes8(word_add d (word j))) s = packz x j) /\
            read events s = let sp = word_sub stackpointer (word 16):int32 in
              APPEND [EventJump(word(pc+ret),ra,T);EventStore(word_add sp (word 12),4);EventStore(word_add sp (word 8),4);
                      EventStore(word_add sp (word 4),4);EventStore(sp,4)]
                     (APPEND (ENUMERATEL rounds (mldsa_sign_packz_iter group width rounds entry branch d a pc)) e))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,len);memory :> bytes(word_sub stackpointer (word 16),16)])` in
  let inv = sub `\i s. read RA s = ra /\ read SP s = sp /\ read A0 s = word_add d (word(width*i+mid)) /\
    read A2 s = word_add a (word(stride*i+center)) /\ read A1 s = word_add a (word endoff) /\ read A3 s = word g1 /\
    (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
    (!j. j<width*i ==> read(memory :> bytes8(word_add d (word j))) s = packz x j) /\
    read events s = APPEND (ENUMERATEL i (mldsa_sign_packz_iter group width rounds entry branch d a pc)) e` in
  let leaf = prove(stmt,
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`x:num->int32`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF;
                WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_WHILE_UP2_TAC (n rounds) (vsubst[n(entry+20),`n:num`] `pc+n`) (vsubst[n(branch+4),`n:num`] `pc+n`) inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (fun j ->
        SUBGOAL_THEN (inst j `aligned 4 (word_add a (word(4*(group*i+j))):int32) /\
         read(memory :> bytes32(word_add a (word(4*(group*i+j))))) s0 = (x:num->int32)(group*i+j)`) STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
                           CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;
                          ASM_SIMP_TAC[ARITH_RULE(inst j `i<rounds ==> group*i+j<256`)]];ALL_TAC]) (0--(group-1)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE (ADD_CLAUSES::addrs)) THEN
      MAP_EVERY (fun j -> let name = "s" ^ string_of_int(j+1) in
        let value = vsubst[mk_var(name,`:riscvstate`),`s:riscvstate`;el j [`A4`;`A5`;`A6`;`A7`],`reg:(riscvstate,int32)component`]
                    (inst j `read reg (s:riscvstate) = (x:num->int32)(group*i+j)`) in
        RISCV_VERBOSE_STEP_TAC exec name THEN SUBGOAL_THEN value ASSUME_TAC THENL
         [ASM_REWRITE_TAC(ADD_CLAUSES::addrs); ALL_TAC] THEN DISCARD_OLDSTATE_TAC name) (0--(group-1)) THEN
      RV32_IMAGE_STEPS_TAC exec ((group+1)--((branch-entry-20)/4+1)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addrs)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[centered] THEN
      ASM_SIMP_TAC[loop] THEN REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (REWRITE_TAC addrs THEN REWRITE_TAC[ENUMERATEL_ADD1;mldsa_sign_packz_iter;ARITH;MAP;APPEND;GSYM APPEND_ASSOC;centered] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      GEN_REWRITE_TAC I [prefix] THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[model] THEN
      SIMP_TAC[divmod;ARITH] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN W(fun (_,w) ->
       if can(find_term((=) `read:(riscvstate,byte)component->riscvstate->byte`)) w then failwith (string_of_term w) else
       let vals = setify(find_terms(fun t -> is_comb t && rator t = `x:num->int32`) w) in
       let vs = map (fun t -> genvar(type_of t)) vals in ACCEPT_TAC(INST(zip vals vs) (BITBLAST_RULE(subst (zip vs vals) w))));
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND]]) in
  mldsa_pack_image_full leaf bounds 16 len rounds;;

let MLDSA_NATIVE_POLYZ_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_packz 44 (layout "mldsa44_polyz_pack") 4 9 64 184 131072 mld_polyz_pack_17);;
