(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_spec.ml";;

needs "lib/riscv/image_exec.ml";;

let MLDSA_ETA2_OUTPUT_STMT =
 `!P i. (!j. j<3*(i+1) ==> P j) <=>
    (!j. j<3*i ==> P j) /\ P(3*i) /\ P(3*i+1) /\ P(3*i+2)`;;

let MLDSA_ETA2_OUTPUT = assume_spec MLDSA_ETA2_OUTPUT_STMT;;

let MLDSA_ETA2_DIVMOD  = assuming_proofs (fun () ->
  let th = prove
   (`!k. k<3 ==> (3*i+k) DIV 3 = i /\ (3*i+k) MOD 3 = k`,
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  end_itlist CONJ (map (fun k -> REWRITE_RULE[ADD_CLAUSES] (MP (SPEC (mk_small_numeral k) th)
      (prove(vsubst[mk_small_numeral k,`k:num`] `k<3`,CONV_TAC NUM_REDUCE_CONV)))) (0--2)));;

let MLDSA_ETA2_BYTE_TAC = W(fun (_,w) ->
  if not(is_eq w && type_of(lhs w) = `:byte`) then failwith ("eta packing: " ^ string_of_term w) else
  let coeffs = setify(find_terms (fun t -> is_comb t && rator t = `x:num->int32`) w) in
  let vars = map (fun t -> genvar(type_of t)) coeffs in
  ACCEPT_TAC(INST (zip coeffs vars) (BITBLAST_RULE(subst (zip vars coeffs) w))));;

let mldsa_rv32_eta2_iter = new_definition
 `mldsa_rv32_eta2_iter entry (d:int32) a pc i =
   CONS (EventJump(word(pc+(entry+208)),word(if i+1<32 then pc+(entry+52) else pc+(entry+212)),(i+1<32)))
   (APPEND (MAP (\j. EventStore(word_add d (word(3*i+j)),1)) [2;1;0])
           (MAP (\j. EventLoad(word_add a (word(4*(8*i+j))),1)) [7;6;5;4;3;2;1;0]))`;;

let MLDSA_RV32_ETA2_BOUNDS_STMT =
 `!n entry d a pc. n<=32 ==> memaccess_inbounds (ENUMERATEL n (mldsa_rv32_eta2_iter entry d a pc))
                                                  [a,1024;d,96] [d,96]`;;

let MLDSA_RV32_ETA2_BOUNDS = assume_spec MLDSA_RV32_ETA2_BOUNDS_STMT;;

let MLDSA_ETA2_BRANCH_STMT =
 `!a:int32 i. i<32 ==>
     (~(word_add (word_add a (word(32*i+16))) (word 32) = word_add a (word 1040)) <=> i+1<32)`;;

let MLDSA_ETA2_BRANCH = assume_spec MLDSA_ETA2_BRANCH_STMT;;

(* lbu and sb use signed offsets from centered pointers. State the same
   address in the sequential and combined forms used by the step rule. *)
let mldsa_eta2_address base step center scale lane =
  let num = mk_small_numeral in
  let off = scale*lane-center in
  let signed = if off<0 then 4294967296+off else off in
  let tag = if base = `a:int32` then `4*(8*i+j)` else `3*i+j` in
  let sub = vsubst[base,`p:int32`; num step,`step:num`;num center,`center:num`;
                   num signed,`offset:num`;vsubst[num lane,`j:num`] tag,`ix:num`] in
  let rhs = sub `word_add p (word ix):int32` in
  let neg = if off<0 then [GSYM(WORD_REDUCE_CONV(mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,num(-off)))))] else [] in
  let equality lhs = prove(mk_eq(sub lhs,rhs),
    REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
  [equality `word_add (word_add p (word(step*i+center))) (word offset):int32`;
   equality `word_add p (word((step*i+center)+offset)):int32`;
   (if off=0 then equality `word_add p (word(step*i+center)):int32` else REFL rhs)];;

let mldsa_polyeta_pack2 ?(extent=0x16f4c) load1 segment_va level entry =
  let num = mk_small_numeral in
  let ie = vsubst[num entry,`entry:num`;num segment_va,`segbase:num`;num extent,`extent:num`;
                  lhs(concl load1),`segbytes:byte list`] in
  let seg = dest_list(rhs(concl load1)) in
  let mc = define_word_list ("rv32im_mldsa_polyeta_pack_" ^ string_of_int entry ^ "_mc")
    (mk_list(fst(chop_list 244 (snd(chop_list (entry-segment_va) seg))),`:byte`)) in
  let exec = RISCV_IMAGE_EXEC_RULE load1 segment_va mc (entry,entry+244) in
  let input = map (mldsa_eta2_address `a:int32` 32 16 4) (0--7)
  and output = map (mldsa_eta2_address `d:int32` 3 2 1) (0--2) in
  let addrs = flat(input @ output) in
  let ptr n = vsubst[num(entry+n),`off:num`] `pc+off` in
  let sreg r n = vsubst[r,`reg:(riscvstate,int32)component`;num n,`j:num`]
     `read reg (s:riscvstate) = word_zx(word_zx((x:num->int32)(8*i+j)):byte):int32` in
  let init i r =
    let n = i+1 in
    let state = mk_var("s" ^ string_of_int n,`:riscvstate`) in
    RISCV_VERBOSE_STEP_TAC exec ("s" ^ string_of_int n) THEN
    SUBGOAL_THEN (vsubst[state,`s:riscvstate`] (sreg r i)) ASSUME_TAC THENL
     [ASM_REWRITE_TAC(addrs @ [ADD_CLAUSES]) THEN
      TRY (AP_TERM_TAC THEN MATCH_MP_TAC MLDSA_PACK_READ_LOW8 THEN
           ASM_SIMP_TAC[REWRITE_RULE[ADD_CLAUSES] (ARITH_RULE(vsubst[num i,`j:num`] `i<32 ==> 8*i+j<256`))]);
      ALL_TAC] THEN DISCARD_OLDSTATE_TAC ("s" ^ string_of_int n) in
  let stm = ie
   `!e d a x pc stackpointer ra.
       aligned 4 (word pc:int32) /\ aligned 4 stackpointer /\ aligned 4 ra /\
       nonoverlapping (word_sub stackpointer (word 32),32) (d,96) /\
       ALLPAIRS nonoverlapping [word_sub stackpointer (word 32),32;d,96] [word pc,extent;a,1024]
       ==> ensures riscv
         (\s. aligned_bytes_loaded s (word(pc+segbase)) segbytes /\
              read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
              C_ARGUMENTS [d;a] s /\ read events s = e /\
              (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j))
         (\s. read PC s = ra /\ read SP s = stackpointer /\
              (!j. j<96 ==> read(memory :> bytes8(word_add d (word j))) s = mld_polyeta_pack_2 x j) /\
              read events s = let sp = word_sub stackpointer (word 32):int32 in
                APPEND [EventJump(word(pc+(entry+240)),ra,T);EventLoad(word_add sp (word 20),4);
                        EventLoad(word_add sp (word 24),4);EventLoad(word_add sp (word 28),4);
                        EventStore(word_add sp (word 12),4);EventStore(word_add sp (word 8),4)]
                 (APPEND (ENUMERATEL 32 (mldsa_rv32_eta2_iter entry d a pc))
                         (APPEND [EventStore(word_add sp (word 20),4);EventStore(word_add sp (word 24),4);
                                  EventStore(word_add sp (word 28),4)] e)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(d,96);memory :> bytes(word_sub stackpointer (word 32),32)])` in
  let inv = ie
   `\i s. read SP s = sp /\ read RA s = ra /\ read A0 s = word_add d (word(3*i+2)) /\
          read A2 s = word_add a (word(32*i+16)) /\ read A1 s = word_add a (word 1040) /\
          read A3 s = word 2 /\ read A4 s = word 16 /\ read A5 s = word 4 /\
          read A6 s = word 32 /\ read A7 s = word 8 /\ read T0 s = word 64 /\
          read(memory :> bytes32(word_add sp (word 28))) s = r0 /\
          read(memory :> bytes32(word_add sp (word 24))) s = r1 /\
          read(memory :> bytes32(word_add sp (word 20))) s = r2 /\
          (!j. j<256 ==> read(memory :> bytes32(word_add a (word(4*j)))) s = x j) /\
          (!j. j<3*i ==> read(memory :> bytes8(word_add d (word j))) s = mld_polyeta_pack_2 x j) /\
          read events s = APPEND (ENUMERATEL i (mldsa_rv32_eta2_iter entry d a pc))
                         (APPEND [EventStore(word_add sp (word 20),4);EventStore(word_add sp (word 24),4);
                                  EventStore(word_add sp (word 28),4)] e)` in
  prove(stm,
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`x:num->int32`;`pc:num`] THEN
    WORD_FORALL_OFFSET_TAC 32 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;LET_DEF;LET_END_DEF;
                WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    MAP_EVERY (uncurry ENSURES_PRESERVED_TAC) ["r0",`S0`;"r1",`S1`;"r2",`S2`] THEN
    ENSURES_WHILE_UP2_TAC `32` (ptr 52) (ptr 212) inv THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--13) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; CONJUNCT1 LT; ENUMERATEL; APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MAP_EVERY (uncurry init) (zip (0--7) [`T1`;`T2`;`T3`;`T4`;`T5`;`T6`;`S0`;`S1`]) THEN
      RV32_IMAGE_STEPS_TAC exec (9--40) THEN
      RULE_ASSUM_TAC(REWRITE_RULE addrs) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `4*(8*i+4) = 32*i+16`] THEN ASM_SIMP_TAC[MLDSA_ETA2_BRANCH] THEN REPEAT CONJ_TAC THEN
      TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ENUMERATEL_ADD1;mldsa_rv32_eta2_iter;MAP;APPEND;GSYM APPEND_ASSOC; ARITH_RULE `4*(8*i+4) = 32*i+16`] THEN
           CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[MLDSA_ETA2_OUTPUT] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[mld_polyeta_pack_2] THEN SIMP_TAC[MLDSA_ETA2_DIVMOD; ARITH] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN MLDSA_ETA2_BYTE_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD;APPEND]]);;

let mldsa_pack_image_full_for image_def load1 segment_va entry extent leaf bounds frame len rounds =
  let n = mk_small_numeral and e = `e:(32 address_uarch_event)list` in
  let leaf = REWRITE_RULE[LET_DEF;LET_END_DEF] leaf in
  let vs,core = strip_forall(concl leaf) in
  let cond,run = dest_imp core in
  let pred,clauses = dest_abs(el 1 (snd(strip_comb run)))
  and _,post = dest_abs(el 2 (snd(strip_comb run))) in
  let start = hd(conjuncts clauses) and event = last(conjuncts post) in
  let image_fn = fst(strip_comb(lhs(snd(strip_forall(concl image_def))))) in
  let image = list_mk_comb(image_fn,[`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]) in
  let image_var = `loaded_image:((32)word#((8)word)list)list` in
  let image_pred = vsubst[image,image_var]
    `ALL (\(p,bs). bytes_loaded s p bs) loaded_image` in
  let emit = `trace:int32->int32->num->int32->int32->(32 address_uarch_event)list` in
  let args = [`d:int32`;`a:int32`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let size = vsubst[n frame,`frame:num`;n len,`len:num`;list_mk_comb(emit,args),`ev:(32 address_uarch_event)list`]
   `?e2. read events s = APPEND e2 e /\ e2 = ev /\
         memaccess_inbounds e2 [a,1024;d,len;word_sub stackpointer (word frame),frame]
                               [d,len;word_sub stackpointer (word frame),frame]` in
  let actual = vsubst[`[]:(32 address_uarch_event)list`,e] (rhs event) in
  let vars = vs @ [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] in
  let span = n extent in
  let stmt = mk_exists(emit,list_mk_forall(vars,
     mk_imp(mk_conj(vsubst[span,`endva:num`] `aligned 4096 (word pc:int32) /\ pc+endva<=2 EXP 32`,list_mk_conj(tl(conjuncts cond))),
            list_mk_comb(fst(strip_comb run),
               [`riscv`;mk_abs(pred,subst [image_pred,start] clauses);
                mk_abs(pred,subst [size,event] post);el 3 (snd(strip_comb run))])))) in
  let loaded = RISCV_EXECUTABLE_LOADED_RULE image_def load1 segment_va in
  prove(stmt, EXISTS_TAC(list_mk_abs(args,actual)) THEN BETA_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL leaf) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MLDSA_PACK_WEAKEN) THEN CONJ_TAC THENL
     [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] loaded) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC actual THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN
      let side = SPEC_ALL bounds in
      let bth = INST [n rounds,`n:num`] side in
      ASSUME_TAC(MP bth (prove(lhand(concl bth),CONV_TAC NUM_REDUCE_CONV))) THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
