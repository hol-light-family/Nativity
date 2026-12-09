(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/image_lift.ml";;
needs "riscv/proofs/consttime.ml";;
needs "mldsa/riscv/lib/mldsa_native.ml";;
needs "mldsa/model/mldsa_native_packing.ml";;

let mldsa_unpack_eta2_events = new_definition
 `mldsa_unpack_eta2_events (d:int32) a pc i =
    let ld = \j. EventLoad(word_add a (word(3*i+j)),1) in
    let st = \j. EventStore(word_add d (word(32*i+4*j)),4) in
    CONS (EventJump(word(pc+228),word(if i+1<32 then pc+16 else pc+232),(i+1<32)))
      [st 7; st 6; st 5; st 4; st 3; st 2; st 1; st 0; ld 2; st 6;
       ld 2; st 5; ld 2; ld 1; st 4; ld 1; st 3; ld 1; st 2; ld 1;
       ld 0; st 1; ld 0; st 0; ld 0]`;;

let mldsa_unpack_t0_events = new_definition
 `mldsa_unpack_t0_events (d:int32) a pc i =
    let ld = \j. EventLoad(word_add a (word(13*i+j)),1) in
    let st = \j. EventStore(word_add d (word(32*i+4*j)),4) in
    CONS (EventJump(word(pc+396),word(if i+1<32 then pc+16 else pc+400),(i+1<32)))
      [st 7; st 6; st 5; st 4; st 3; st 2; st 1; st 0; ld 12; st 7;
       ld 11; st 6; ld 11; st 6; ld 10; st 6; ld 9; st 5; ld 9; st 5;
       ld 8; st 4; ld 8; st 4; ld 7; st 4; ld 6; st 3; ld 6; st 3;
       ld 5; st 3; ld 4; st 2; ld 4; st 2; ld 3; st 1; ld 3; st 1;
       ld 2; st 1; ld 1; st 0; ld 1; st 0; ld 0]`;;

let MLDSA_SIGNING_UNPACK8_PREFIX = prove
 (`!P i. (!j. j<8*(i+1) ==> P j) <=>
    (!j. j<8*i ==> P j) /\ P(8*i) /\ P(8*i+1) /\ P(8*i+2) /\ P(8*i+3) /\
    P(8*i+4) /\ P(8*i+5) /\ P(8*i+6) /\ P(8*i+7)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < 8*i \/ j=8*i \/ j=8*i+1 \/ j=8*i+2 \/ j=8*i+3 \/ j=8*i+4 \/ j=8*i+5 \/ j=8*i+6 \/ j=8*i+7` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]);;

let MLDSA_SIGNING_UNPACK8_BRANCH = prove
 (`!a:int32 i. i<32 ==>
    (~(word_add (word_add a (word(32*i+16))) (word 32) = word_add a (word 1040)) <=> i+1<32)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN
  REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<32 ==> (32*i+16)+32<4294967296`] THEN ASM_ARITH_TAC);;

let mldsa_unpack_statement mc sub image =
    let loaded,pc0,layout,extra =
      match image with
      | Some (image_fn,entry,extent) ->
        let n = mk_small_numeral in
        vsubst[image_fn,`image:num->num->num->num->(int32#byte list)list`]
          `ALL (\(a,b). bytes_loaded s a b) ((image:num->num->num->num->(int32#byte list)list) pc addr_memcpy addr_memset addr_randombytes)`,
        vsubst[n entry,`entry:num`] `word(pc+entry):int32`,
        vsubst[n extent,`extent:num`]
          `aligned 4096 (word pc:int32) /\ pc+extent<=2 EXP 32 /\ nonoverlapping (d:int32,1024) (word pc,extent)`,
        [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
      | None -> vsubst[lhs(concl mc),`mc:byte list`] `aligned_bytes_loaded s (word pc) mc`,
        `word pc:int32`, sub `nonoverlapping (d:int32,1024) (word pc,size)`,[] in
    let run = sub(vsubst[mk_abs(`s:riscvstate`,loaded),`code:riscvstate->bool`;pc0,`pc0:int32`;layout,`layout:bool`]
     `aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,len) /\ layout
      ==> ensures riscv
        (\s. code s /\ read PC s = pc0 /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
             (!j. j<len ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
        (\s. read PC s = ra /\ (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = unpack_coeff x j) /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace d a (pc:num) ra /\
                   memaccess_inbounds e2 [a,len;d,1024] [d,1024]))
        (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3;T4] ,, MAYCHANGE [events] ,,
         MAYCHANGE [memory :> bytes(d,1024)])`) in
    let bind = list_mk_forall([`e:(32 address_uarch_event)list`;`d:int32`;`a:int32`;`x:num->byte`;`pc:num`] @ extra @ [`ra:int32`],run) in
    mk_exists(`trace:int32->int32->num->int32->(32 address_uarch_event)list`,rhs(concl(DEPTH_CONV BETA_CONV bind)));;

(* eta=2 and t0 both unpack_coeff eight coefficients per iteration. In each
   case the sequence of loads and intermediate stores comes from its
   own ELF symbol. The shared loop argument works for arbitrary bytes. *)
let mldsa_unpack8_slice mc size stride center bias unpack_coeff events =
  let n = mk_small_numeral in
  let exec = RISCV_MK_EXEC_RULE mc in
  let decoder = fst(strip_comb(lhs(concl(SPEC_ALL unpack_coeff)))) in
  let iter = fst(strip_comb(lhs(concl(SPEC_ALL events)))) in
  let sub = vsubst[n (32*stride),`len:num`;n size,`size:num`;n stride,`stride:num`;
    n center,`center:num`;n bias,`bias:num`;n (size-4),`ret:num`;decoder,`unpack_coeff:(num->byte)->num->int32`;
    iter,`iter:int32->int32->num->num->(32 address_uarch_event)list`] in
  let stmt = mldsa_unpack_statement mc sub in
  let bounds = prove(sub `!n (d:int32) (a:int32) (pc:num). n<=32 ==> memaccess_inbounds (ENUMERATEL n (iter d a pc))
                              [a,len;d,1024] [d,1024]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[events;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let normalize = REWRITE_TAC[GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[ADD_CLAUSES] in
  let address p center stride k =
    let n = mk_small_numeral in
    let sign = if k<center then n (4294967296+k-center) else n(k-center) in
    let pre = vsubst[p,`p:int32`;n center,`c:num`;n stride,`step:num`;sign,`n:num`]
       `word_add (word_add p (word(step*i+c))) (word n):int32` in
    let post = vsubst[p,`p:int32`;n stride,`step:num`;n k,`k:num`]
       `word_add p (word(step*i+k)):int32` in
    let post = rhs(concl(REWRITE_CONV[ADD_CLAUSES] post)) in
    let neg = if k<center then [GSYM(WORD_REDUCE_CONV
      (mk_icomb(`word_neg:int32->int32`,mk_icomb(`word:num->int32`,n(center-k)))))] else [] in
    let th = prove(mk_eq(pre,post),REWRITE_TAC[WORD_ADD] THEN REWRITE_TAC neg THEN CONV_TAC WORD_RULE) in
    [th;REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] th;
     (if k=center then REWRITE_RULE[WORD_ADD_0] th else th)] in
  let source = flat(map (address `a:int32` center stride) (0--(stride-1)))
  and dest = flat(map (address `d:int32` 16 32) [0;4;8;12;16;20;24;28]) in
  let addresses = source @ dest @ [ARITH_RULE `4*(8*i+j) = 32*i + 4*j`] in
  let divmod = prove
    (`!k. k<8 ==> (8*i+k) DIV 8 = i /\ (8*i+k) MOD 8 = k`,
     REPEAT STRIP_TAC THENL
      [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `k:num`;
       MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `i:num`] THEN ASM_ARITH_TAC) in
  let trace = sub `\(d:int32) (a:int32) pc ra. CONS (EventJump(word(pc+ret),ra:int32,T))
                     (ENUMERATEL 32 (iter d a pc))` in
  let leaf = prove(stmt None,
  EXISTS_TAC trace THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_WHILE_UP2_TAC `32` `pc+16` (sub `pc+ret`)
   (sub `\i s. read RA s = ra /\ read A2 s = word_add d (word(32*i+16)) /\
          read A1 s = word_add a (word(stride*i+center)) /\ read A0 s = word_add d (word 1040) /\
          read A3 s = word bias /\
          (!j. j<len ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\
          (!j. j<8*i ==> read(memory :> bytes32(word_add d (word(4*j)))) s = unpack_coeff x j) /\
          read events s = APPEND (ENUMERATEL i (iter d a (pc:num))) e`) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;CONJUNCT1 LT;ENUMERATEL;APPEND];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun k ->
      let j = mk_small_numeral k in
      SUBGOAL_THEN (vsubst[j,`k:num`]
       (sub `read(memory :> bytes8(word_add a (word(stride*i+k)))) s0 = (x:num->byte)(stride*i+k)`))
       ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE(vsubst[j,`k:num`] (sub `i<32 ==> stride*i+k<len`))];ALL_TAC])
      (0--(stride-1)) THEN
    MAP_EVERY (fun k -> SUBGOAL_THEN
      (vsubst[mk_small_numeral k,`k:num`] `aligned 4 (word_add d (word(32*i+k)):int32)`)
      ASSUME_TAC THENL [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
         CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE; ALL_TAC ]) [0;4;8;12;16;20;24;28] THEN
    RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses)) THEN
    (let step n =
      RV32_IMAGE_STEPS_TAC exec [n] THEN RULE_ASSUM_TAC(REWRITE_RULE(ADD_CLAUSES::addresses)) in
    MAP_EVERY step (1--((size-20)/4)) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MLDSA_SIGNING_UNPACK8_BRANCH] THEN REPEAT CONJ_TAC THEN
    TRY (COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (W(fun (_,w) -> if type_of(lhs w) = `:int32` && not (can (find_term ((=) `x:num->byte`)) w) then CONV_TAC WORD_RULE else NO_TAC) THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ENUMERATEL_ADD1;events;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC] THEN
      normalize THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN

    GEN_REWRITE_TAC I [MLDSA_SIGNING_UNPACK8_PREFIX] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[unpack_coeff] THEN
    SIMP_TAC[(CONV_RULE NUM_REDUCE_CONV (SPEC `0` divmod) |> REWRITE_RULE[ADD_CLAUSES]);
      divmod;ARITH;LET_DEF;LET_END_DEF] THEN REWRITE_TAC[ARITH_RULE `4*(8*i) = 32*i`;ARITH_RULE `4*(8*i+j) = 32*i+4*j`] THEN
    normalize THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN  W(fun (_,w) ->
      let b = `x:num->byte` in
      let bytes = setify(find_terms(fun t -> is_comb t && rator t=b) w) in
      let vars = map (fun t -> genvar(type_of t)) bytes in
      if length bytes > 0 && is_eq w && not (can(find_term (fun t -> is_const t && name_of t = "read")) w) then ACCEPT_TAC(INST (zip bytes vars) (BITBLAST_RULE (subst (zip vars bytes) w))) else failwith "packed coefficient equality"));
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
    ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
    EXISTS_TAC (sub `CONS (EventJump(word(pc+ret),ra:int32,T)) (ENUMERATEL 32 (iter (d:int32) (a:int32) pc))`) THEN
    REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
     [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC; MATCH_MP_TAC bounds THEN ARITH_TAC]]) in
  leaf,stmt;;

let mldsa_unpack_eta4_events = new_definition
 `mldsa_unpack_eta4_events (d:int32) a pc i =
    let ld = EventLoad(word_add a (word i),1) in
    let st = \j. EventStore(word_add d (word(8*i+j)),4) in
    CONS (EventJump(word(pc+52),word(if i+1<128 then pc+8 else pc+56),(i+1<128)))
      [st 4;st 0;ld;st 0;ld]`;;

let MLDSA_SIGNING_UNPACK2_PREFIX = prove
 (`!P i. (!j. j<2*(i+1) ==> P j) <=> (!j. j<2*i ==> P j) /\ P(2*i) /\ P(2*i+1)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j<2*i \/ j=2*i \/ j=2*i+1` MP_TAC THENL
     [ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[]]]);;

let MLDSA_SIGNING_UNPACK_ETA4_BRANCH = prove
 (`!a:int32 i. i<128 ==> (~(word_add (word_add a (word i)) (word 1)=word_add a (word 128)) <=> i+1<128)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;RISCV_WORD_ADD_LCANCEL_EQ] THEN REWRITE_TAC[
   GSYM VAL_EQ;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT;ARITH_RULE `i<128 ==> i+1<4294967296`] THEN ASM_ARITH_TAC);;

let mldsa_unpack_eta4_slice mc =
  let exec = RISCV_MK_EXEC_RULE mc in
  let stmt = mldsa_unpack_statement mc
    (vsubst[`128`,`len:num`;`60`,`size:num`;`mld_polyeta_unpack_4`,`unpack_coeff:(num->byte)->num->int32`]) in
  let trace = `\d a pc ra. CONS (EventJump(word(pc+56),ra:int32,T))
                    (ENUMERATEL 128 (mldsa_unpack_eta4_events d a pc))` in
  let bounds = prove
   (`!k d a pc. k<=128 ==> memaccess_inbounds (ENUMERATEL k (mldsa_unpack_eta4_events d a pc)) [a,128;d,1024] [d,1024]`,
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[mldsa_unpack_eta4_events;LET_DEF;LET_END_DEF] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in
  let leaf = prove(stmt None,
    EXISTS_TAC trace THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    ENSURES_WHILE_UP2_TAC `128` `pc+8` `pc+56`
     `\i s. read RA s = ra /\ read A0 s = word_add d (word(8*i)) /\
            read A1 s = word_add a (word i) /\ read A2 s = word_add a (word 128) /\ read A3 s = word 4 /\
            (!j. j<128 ==> read(memory :> bytes8(word_add a (word j))) s=x j) /\
            (!j. j<2*i ==> read(memory :> bytes32(word_add d (word(4*j)))) s=mld_polyeta_unpack_4 x j) /\
            read events s = APPEND (ENUMERATEL i (mldsa_unpack_eta4_events d a pc)) e` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES;WORD_ADD_0;CONJUNCT1 LT;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read(memory :> bytes8(word_add a (word i))) s0=(x:num->byte) i` ASSUME_TAC THENL
       [ASM_SIMP_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `aligned 4 (word_add d (word(8*i)):int32)` ASSUME_TAC THENL
       [MATCH_MP_TAC ALIGNED_WORD_ADD THEN ASM_REWRITE_TAC[ALIGNED_WORD;DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC NUMBER_RULE;ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--12) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLDSA_SIGNING_UNPACK_ETA4_BRANCH] THEN REPEAT CONJ_TAC THEN
      TRY(COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY(REWRITE_TAC[ENUMERATEL_ADD1;mldsa_unpack_eta4_events;LET_DEF;LET_END_DEF;APPEND;GSYM APPEND_ASSOC;
                      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] THEN
          CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
      GEN_REWRITE_TAC I [MLDSA_SIGNING_UNPACK2_PREFIX] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[mld_polyeta_unpack_4;ARITH_RULE `(2*i) DIV 2=i`;MOD_MULT;ARITH_RULE `(2*i+1) DIV 2=i`;MOD_MULT_ADD;ARITH;LET_DEF;LET_END_DEF;
                  ARITH_RULE `4*(2*i)=8*i`;ARITH_RULE `4*(2*i+1)=8*i+4`] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];
      ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec [1] THEN ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
      EXISTS_TAC `CONS (EventJump(word(pc+56),ra:int32,T)) (ENUMERATEL 128 (mldsa_unpack_eta4_events d a pc))` THEN
      REWRITE_TAC[APPEND] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN CONJ_TAC THENL
       [DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;MATCH_MP_TAC bounds THEN ARITH_TAC]]) in
  leaf,stmt;;

let mldsa_unpack_image_full (leaf,stmt) mc image_def load1 segment_va entry extent =
  let size = length(dest_list(rhs(concl mc))) in
  let segment = RISCV_SEGMENT_CODE_RULE load1 segment_va mc (entry,entry+size) in
  let image = RISCV_EXECUTABLE_LOADED_RULE image_def load1 segment_va in
  let code = GENL (fst(strip_forall(concl image)))
    (IMP_TRANS (SPEC_ALL image) (SPEC_ALL segment)) in
  let image_fn = fst(strip_comb(lhs(snd(strip_forall(concl image_def))))) in
  prove(stmt (Some (image_fn,entry,extent)), RISCV_IMAGE_SUBROUTINE_TAC leaf code);;

(* Pinned eta=2 instruction slice. The image lift checks every byte. *)
let rv32_mldsa_polyeta_unpack_2_mc = define_word_list "rv32_mldsa_polyeta_unpack_2_mc"
  (term_of_bytes (Bytes.of_string "\x13\x06\x05\x01\x93\x85\x15\x00\x13\x05\x05\x41\x93\x06\x20\x00\
    \x03\xc7\xf5\xff\x13\x77\x77\x00\x23\x28\xe6\xfe\x83\xc7\xf5\xff\
    \x93\x97\xa7\x01\x93\xd7\xd7\x01\x23\x2a\xf6\xfe\x03\xc8\xf5\xff\
    \x83\xc8\x05\x00\x13\x58\x68\x00\x93\x98\x28\x00\x93\xf8\x48\x00\
    \x33\xe8\x08\x01\x23\x2c\x06\xff\x83\xc8\x05\x00\x93\x98\xc8\x01\
    \x93\xd8\xd8\x01\x23\x2e\x16\xff\x83\xc2\x05\x00\x33\x87\xe6\x40\
    \x93\x92\x92\x01\x93\xd2\xd2\x01\x23\x20\x56\x00\x03\xc3\x05\x00\
    \x83\xc3\x15\x00\xb3\x87\xf6\x40\x33\x88\x06\x41\x13\x53\x73\x00\
    \x93\x93\x13\x00\x93\xf3\x63\x00\x33\xe3\x63\x00\x23\x22\x66\x00\
    \x83\xc3\x15\x00\xb3\x88\x16\x41\xb3\x82\x56\x40\x33\x83\x66\x40\
    \x93\x93\xb3\x01\x93\xd3\xd3\x01\x23\x24\x76\x00\xb3\x83\x76\x40\
    \x03\xce\x15\x00\x23\x28\xe6\xfe\x23\x2a\xf6\xfe\x23\x2c\x06\xff\
    \x23\x2e\x16\xff\x13\x57\x5e\x00\x33\x87\xe6\x40\x23\x20\x56\x00\
    \x23\x22\x66\x00\x23\x24\x76\x00\x23\x26\xe6\x00\x13\x06\x06\x02\
    \x93\x85\x35\x00\xe3\x16\xa6\xf2\x67\x80\x00\x00"));;

(* Pinned eta=4 instruction slice. The image lift checks every byte. *)
let rv32_mldsa_polyeta_unpack_4_mc = define_word_list "rv32_mldsa_polyeta_unpack_4_mc"
  (term_of_bytes (Bytes.of_string "\x13\x86\x05\x08\x93\x06\x40\x00\x03\xc7\x05\x00\x13\x77\xf7\x00\
    \x23\x20\xe5\x00\x83\xc7\x05\x00\x33\x87\xe6\x40\x93\x85\x15\x00\
    \x93\xd7\x47\x00\xb3\x87\xf6\x40\x23\x20\xe5\x00\x23\x22\xf5\x00\
    \x13\x05\x85\x00\xe3\x9a\xc5\xfc\x67\x80\x00\x00"));;

let mldsa_polyeta_unpack_2_slice =
  mldsa_unpack8_slice rv32_mldsa_polyeta_unpack_2_mc 236 3 1 2
    mld_polyeta_unpack_2 mldsa_unpack_eta2_events;;

let mldsa_polyeta_unpack_4_slice =
  mldsa_unpack_eta4_slice rv32_mldsa_polyeta_unpack_4_mc;;
