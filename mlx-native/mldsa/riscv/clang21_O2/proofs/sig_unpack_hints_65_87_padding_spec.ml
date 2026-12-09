(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/sig_unpack_hints_65_87_count_spec.ml";;

let mldsa_hint_padding_event = new_definition
 `mldsa_hint_padding_event omega scan (a:int32) pc i =
   [EventJump(word(pc+(scan+16)),word(if i+1<omega then pc+scan else pc+(scan+20)),(i+1<omega));
    EventJump(word(pc+(scan+4)),word(pc+(scan+8)),F);EventLoad(word_add a (word i),1)]`;;

(* The scan has the same five instructions in both images. Level 87
   uses one more instruction to form the buffer pointer before the scan. *)
let mldsa_sig_unpack_hints_padding_result exec rows omega hint_base check_pc
    scan_pc failure_pc return_pc =
  let setup_steps = (scan_pc-check_pc)/4 in
  let scan_input_events =
    mk_comb (`read events:riscvstate->(32 address_uarch_event)list`,
             mk_var ("s" ^ string_of_int setup_steps,`:riscvstate`)) in
  let at tm =
    vsubst (map (fun (name,value) -> mk_numeral (num_of_string value),
                                     mk_var (name,`:num`))
      ["rows",string_of_int rows; "last_row",string_of_int (rows-1);
       "omega",string_of_int omega; "limit",string_of_int (omega-1);
       "neg_omega",Int64.to_string (Int64.sub 4294967296L (Int64.of_int omega));
       "hint_base",string_of_int hint_base; "check_pc",string_of_int check_pc;
       "row_branch",string_of_int (check_pc+8);
       "row_fallthrough",string_of_int (check_pc+12);
       "count_branch",string_of_int (check_pc+16);
       "count_fallthrough",string_of_int (check_pc+20);
       "scan_pc",string_of_int scan_pc;
       "nonzero_branch",string_of_int (scan_pc+4);
       "scan_end",string_of_int (scan_pc+20);
       "failure_pc",string_of_int failure_pc; "return_pc",string_of_int return_pc]) tm in
  let bounds = prove
   ((at `!n a pc start. start+n<=omega ==>
      memaccess_inbounds (ENUMERATEL n (\j. mldsa_hint_padding_event omega scan_pc a pc (start+j))) [a,omega] []`),
    INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL;memaccess_inbounds_def;ALL];ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL;MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [REWRITE_TAC[mldsa_hint_padding_event] THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]) in

  let counter = prove
   ((at `!i. i<omega ==>
       word_add (word_neg(word(omega-i))) (word 1):int32 = word_neg(word(omega-(i+1)))`),
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (at `omega-i = (omega-(i+1))+1`) (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_ARITH_TAC;REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]) in

  let branch = prove
   ((at `!i. i<=omega ==> (~(word_neg(word(omega-i)):int32 = word 0) <=> i<omega)`),
    REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_NEG_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ;VAL_WORD;VAL_WORD_0;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `omega-i<4294967296`)] THEN ARITH_TAC) in

  let stop_exists = prove
   ((at `!start b:num->byte. start<=omega ==>
       ?stop. start<=stop /\ stop<=omega /\
              (!j. start<=j /\ j<stop ==> b j = word 0) /\
              (stop<omega ==> ~(b stop = word 0))`),
    REPEAT STRIP_TAC THEN
    MP_TAC (fst(EQ_IMP_RULE(BETA_RULE
      (SPEC (at `\i:num. start<=i /\ i<=omega /\ (i=omega \/ ~((b:num->byte) i=word 0))`) num_WOP)))) THEN
    ANTS_TAC THENL [EXISTS_TAC (mk_small_numeral omega) THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `stop:num`
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (LABEL_TAC "least"))) THEN
    EXISTS_TAC `stop:num` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN (at `j<=omega`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      REMOVE_THEN "least" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ASM_MESON_TAC[LT_REFL]]) in

  let padding = prove
   ((at `!a pc start stop b.
      aligned 4096 (word pc:int32) /\ start<omega /\ start<=stop /\ stop<=omega /\
      (!j. start<=j /\ j<stop ==> b j = word 0) /\
      (stop<omega ==> ~(b stop = word 0))
      ==> ?delta. !e.
      ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+scan_pc) /\
             read A0 s = word_neg(word(omega-start)) /\ read A1 s = word_add a (word start) /\
             (!j. j<omega ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\ read events s = e)
        (\s. read PC s = word(if (stop:num) = omega then pc+scan_end else pc+failure_pc) /\
             ((stop:num) = omega ==> read A0 s = word 0) /\
             read events s = APPEND delta e /\ memaccess_inbounds delta [a,omega] [])
        (MAYCHANGE [PC;A0;A1;A2] ,, MAYCHANGE [events])`),
    let scan = at `ENUMERATEL (stop-start) (\j. mldsa_hint_padding_event omega scan_pc a pc (start+j))` in
    let bad = (at `[EventJump(word(pc+nonzero_branch),word(pc+failure_pc),T);EventLoad(word_add a (word stop):int32,1)]`) in
    let zx_zero = BITBLAST_RULE `(word_zx (v:byte):int32) = word 0 <=> v = word 0` in
    let failure =
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read(memory :> bytes8(word_add a (word stop))) s0 = (b:num->byte) stop /\
                    ~(b stop = word 0)` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[zx_zero;GSYM APPEND_ASSOC;MEMACCESS_INBOUNDS_APPEND;APPEND] THEN
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC in
    let success =
      MATCH_MP_TAC ENSURES_ALREADY THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SUB_REFL;WORD_NEG_0] THEN
        MATCH_MP_TAC bounds THEN ASM_ARITH_TAC;
        SUBSUMED_ID_MAYCHANGE_TAC] in
    let run last finish =
      ENSURES_WHILE_AUP2_TAC `start:num` `stop:num` (at `pc+scan_pc`) last
      (at `\i s. read A0 s = word_neg(word(omega-i)) /\ read A1 s = word_add a (word i) /\
             (!j. j<omega ==> read(memory :> bytes8(word_add a (word j))) s = b j) /\
             read events s = APPEND
               (ENUMERATEL (i-start) (\j. mldsa_hint_padding_event omega scan_pc a pc (start+j))) e`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_REFL;ENUMERATEL;APPEND];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN (at `i<omega /\ i+1<=omega /\ read(memory :> bytes8(word_add a (word i))) s0 = word 0`)
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE (at `i<stop /\ stop<=omega ==> i<omega /\ i+1<=omega`)];ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--5) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_SIMP_TAC[WORD_ZX_0;counter;branch] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[ARITH_RULE `start<=i ==> (i+1)-start = (i-start)+1 /\ start+(i-start)=i`;
        ENUMERATEL_ADD1;mldsa_hint_padding_event;GSYM APPEND_ASSOC;APPEND] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN finish] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC (at `(stop:num) = omega`) THENL
     [EXISTS_TAC scan THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN run (at `pc+scan_end`) success;
      EXISTS_TAC (list_mk_icomb "APPEND" [bad;scan]) THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (at `stop<omega`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_CASES_TAC `start:num=stop` THENL
       [ASM_REWRITE_TAC[SUB_REFL;ENUMERATEL;APPEND_NIL] THEN failure;
        run (at `pc+scan_pc`)
          (SUBGOAL_THEN (at `memaccess_inbounds (ENUMERATEL (stop-start)
            (\j. mldsa_hint_padding_event omega scan_pc a pc (start+j))) [a,omega] []`) ASSUME_TAC THENL
             [MATCH_MP_TAC bounds THEN ASM_ARITH_TAC;failure])]]) in

  prove
   ((at `!sig pc row n b.
      aligned 4096 (word pc:int32) /\ row<rows /\ n<=omega
      ==> ?delta. !e.
      ensures riscv
        (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
             read PC s = word(pc+check_pc) /\ read S0 s = sig /\ read S1 s = word row /\ read S3 s = word n /\
             (!j. j<omega ==> read(memory :> bytes8(word_add (word_add sig (word hint_base)) (word j))) s = b j) /\
             read events s = e)
        (\s. read PC s = word(pc+return_pc) /\
             C_RETURN s = (if (row:num) = last_row /\ ~(!j. n<=j /\ j<omega ==> b j = word 0)
                           then word 4294967295 else word 0) /\
             read events s = APPEND delta e /\ memaccess_inbounds delta [word_add sig (word hint_base),omega] [])
        (MAYCHANGE [PC;A0;A1;A2;S0] ,, MAYCHANGE [events])`),
    let init row =
      REWRITE_TAC[C_RETURN] THEN ENSURES_INIT_TAC "s0" THEN
      RV32_IMAGE_STEPS_TAC exec (1--3) THEN MLDSA_SIGNING_BRANCH_TAC THEN
      (if row then RV32_IMAGE_STEPS_TAC exec [4;5] THEN MLDSA_SIGNING_BRANCH_TAC else ALL_TAC) in
    let conclude =
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
      REPEAT CONJ_TAC THEN
      (MLDSA_SIGNING_TRACE_TAC ORELSE DISCHARGE_MEMACCESS_INBOUNDS_TAC) in
    let finish guard =
      RULE_ASSUM_TAC(fun th -> if concl th=guard then th else REWRITE_RULE[ASSUME guard] th) THEN
      RV32_IMAGE_STEPS_TAC exec [setup_steps+2] THEN conclude in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (at `((word row:int32) = word last_row <=> (row:num) = last_row) /\
                  (limit < val (word n:int32) <=> (n:num) = omega)`) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[GSYM VAL_EQ];ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE (at `row<rows ==> row<4294967296`);
        ARITH_RULE (at `n<=omega ==> n<4294967296`)] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC (at `(row:num) = last_row`) THENL
     [ASM_CASES_TAC (at `(n:num) = omega`) THENL
       [META_EXISTS_TAC THEN GEN_TAC THEN
        ASM_REWRITE_TAC[ARITH_RULE (at `~(omega<=j /\ j<omega)`)] THEN init true THEN conclude;
        ALL_TAC];
      META_EXISTS_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN init false THEN conclude] THEN
    SUBGOAL_THEN (at `n<omega`) ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    MP_TAC (SPECL [`n:num`;`b:num->byte`] stop_exists) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `stop:num` STRIP_ASSUME_TAC) THEN
    MP_TAC (SPECL [(at `word_add sig (word hint_base):int32`);`pc:num`;`n:num`;`stop:num`;`b:num->byte`]
      padding) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `scan_events:(32 address_uarch_event)list` (LABEL_TAC "scan")) THEN
    SUBGOAL_THEN (at `(!j. n<=j /\ j<omega ==> (b:num->byte) j=word 0) <=> (stop:num) = omega`) ASSUME_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN ASM_CASES_TAC (at `(stop:num) = omega`) THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN (at `stop<omega`) ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[]];
        DISCH_TAC THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC (at `let before_scan =
        APPEND (scan_events:(32 address_uarch_event)list) [EventJump(word(pc+count_branch),word(pc+count_fallthrough),F);
                            EventJump(word(pc+row_branch),word(pc+row_fallthrough),F)] in
      if (stop:num) = omega then CONS (EventJump(word(pc+scan_end),word(pc+return_pc),T)) before_scan
      else before_scan`) THEN
    GEN_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN init true THEN
    RV32_IMAGE_STEPS_TAC exec (6--setup_steps) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [WORD_RULE (at `word_add (word_add (word n) sig) (word hint_base):int32 =
                 word_add (word_add sig (word hint_base)) (word n)`)]) THEN
    SUBGOAL_THEN (at `word_add (word n) (word neg_omega):int32 = word_neg(word(omega-n))`) ASSUME_TAC THENL
     [SUBGOAL_THEN (at `n+(omega-n)=omega`) MP_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `word:num->int32`) THEN
      REWRITE_TAC[WORD_ADD;GSYM(WORD_REDUCE_CONV (at `word_neg(word omega):int32`))] THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th -> REWRITE_RULE[ASSUME (at `word_add (word n) (word neg_omega):int32 = word_neg(word(omega-n))`)] th) THEN
    REMOVE_THEN "scan" (MP_TAC o SPEC scan_input_events) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int (setup_steps+1)) THEN
    ASM_CASES_TAC (at `(stop:num) = omega`) THENL [finish (at `(stop:num) = omega`);finish (at `~((stop:num) = omega)`)]);;

let MLDSA_SIG_UNPACK_HINTS_65_PADDING_RESULT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_padding_result
    MLDSA_HINT_COUNT65_EXEC
    6 55 3248 0xc478 0xc49c 0xc4f4 0xc4f8);;

let MLDSA_SIG_UNPACK_HINTS_87_PADDING_RESULT  = assuming_proofs (fun () ->
  mldsa_sig_unpack_hints_padding_result
    MLDSA_HINT_COUNT87_EXEC
    8 75 4544 0x108b4 0x108dc 0x10938 0x1093c);;
