(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_x4_lane_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* XOR accepts overlapping source buffers, including the single padding
   byte passed four times by mld_keccak_absorb_once_x4. Extraction writes
   four separate buffers. Both routines admit arbitrary byte alignment. *)
let mldsa_rv32_x4_bytes xor =
  let num = mk_small_numeral in
  let exec,lanes,entry,ret,heads,iter =
    if xor then MLDSA_X4_XOR_EXEC,MLDSA_X4_XOR_LANES,layout "mldsa_keccakf1600x4_xor_bytes",
      0x4fa8,[0x4f14;0x4f3c;0x4f64;0x4f8c],`mldsa_keccak_xor_iter`
    else MLDSA_X4_EXTRACT_EXEC,MLDSA_X4_EXTRACT_LANES,
      layout "mldsa_keccakf1600x4_extract_bytes",0x4f00,[0x4e94;0x4eb4;0x4ed0;
      0x4eec],`mldsa_keccak_extract_iter` in
  let state i = if i=0 then `a:int32` else vsubst[num(200*i),`k:num`] `word_add a (word k):int32` in
  let ptr i = mk_comb(`d:num->int32`,num i) in
  let buffers = mk_list(map (fun i -> mk_pair(ptr i,`len:num`)) (0--3),`:int32#num`) in
  let regions = if xor then `[a:int32,800]` else buffers in
  let reads = mk_cons `a:int32,800` buffers in
  let cond = if xor then vsubst[buffers,`ds:(int32#num)list`]
    `nonoverlapping (a:int32,800) (word pc,libmldsa_size) /\ ALL (nonoverlapping (a,800)) ds` else
    vsubst[buffers,`ds:(int32#num)list`] `PAIRWISE nonoverlapping ds /\ ALLPAIRS nonoverlapping ds [a:int32,800;word pc,libmldsa_size]` in
  let pre = if not xor then `T` else `!i. i<4 ==> read(memory :> bytes((d:num->int32) i,len)) s = (M:num->num) i` in
  let post = if xor then
    `!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s =
                word_xor ((S:num->1600 word) i) (word(2 EXP (8*off)*(M:num->num) i))` else
    `!i. i<4 ==> read(memory :> bytes((d:num->int32) i,len)) s =
               val((S:num->1600 word) i) DIV 2 EXP (8*off) MOD 2 EXP (8*len)` in
  let s = `s:riscvstate` in
  let writes = mk_list(map (fun reg -> vsubst[reg,`reg:int32#num`] `memory :> bytes reg`) (dest_list regions),
    `:(riscvstate,num)component`) in
  let argv = mk_list([`a:int32`] @ map ptr (0--3) @ [`word off:int32`;`word len:int32`],`:int32`) in
  let body = vsubst[num entry,`entry:num`;argv,`argv:int32 list`;cond,`separated:bool`;mk_abs(s,pre),`input_values:riscvstate->bool`;
    mk_abs(s,post),`output_values:riscvstate->bool`;regions,`ws:(int32#num)list`;reads,`rs:(int32#num)list`;
    writes,`writes:((riscvstate,num)component)list`]
   `aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 ra /\ off+len<=200 /\ separated ==>
    ensures riscv
     (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc+entry) /\ read RA s = ra /\ C_ARGUMENTS argv s /\
          (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s = (S:num->1600 word) i) /\
          input_values s /\ read events s = e)
     (\s. read PC s = ra /\ output_values s /\ (?e2. read events s = APPEND e2 e /\ e2 = trace a (d:num->int32) off len pc ra /\
          memaccess_inbounds e2 rs ws))
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (writes:((riscvstate,num)component)list))` in
  let args = [`e:(32 address_uarch_event)list`;`a:int32`;`d:num->int32`;`off:num`;`len:num`;`S:num->1600 word`] @
     (if xor then [`M:num->num`] else []) @ [`pc:num`;`cp:num`;`ms:num`;`rb:num`;`ra:int32`] in
  let trace = find (fun v -> name_of v = "trace") (frees body) in
  let stmt = mk_exists(trace,list_mk_forall(args,body)) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open four-lane byte theorem" in
  let phi i = list_mk_icomb "ENUMERATEL" [`len:num`;list_mk_comb(iter,[state i;ptr i;`off:num`;`len:num`;
     vsubst[num(el i heads-(if xor then 16 else 12)),`k:num`] `pc+k:num`])] in
  let evs = vsubst[num entry,`entry:num`;num(entry+4),`next:num`;num ret,`ret:num`]
    (vsubst[phi 0,`h0:(32 address_uarch_event)list`;phi 1,`h1:(32 address_uarch_event)list`;
            phi 2,`h2:(32 address_uarch_event)list`;phi 3,`h3:(32 address_uarch_event)list`]
    `CONS (EventJump(word(pc+ret),ra:int32,T)) (if len=0 then [EventJump(word(pc+entry),word(pc+ret),T)]
       else APPEND h3 (APPEND h2 (APPEND h1 (APPEND h0 [EventJump(word(pc+entry),word(pc+next),F)]))))`) in
  let witness = list_mk_abs([`a:int32`;`d:num->int32`;`off:num`;`len:num`;`pc:num`;`ra:int32`],evs) in
  let local_ptr i = mk_var("p" ^ string_of_int i,`:int32`) in
  let call i n =
    LABEL_TAC "lane" (el i lanes) THEN
    MLDSA_SIGNING_CALL_TAC exec "lane" ([`read events s`;state i;local_ptr i;`off:num`;`len:num`;mk_comb(`S:num->1600 word`,num i)] @
      (if xor then [mk_comb(`M:num->num`,num i)] else []) @ [`pc:num`]) n THEN
    W(fun (_,w) -> if is_eq w || is_conj w then
       REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE)
       else ALL_TAC) in
  let simulate = if xor then
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN call 0 5 THEN RV32_IMAGE_STEPS_TAC exec (6--8) THEN call 1 9 THEN
    RV32_IMAGE_STEPS_TAC exec (10--12) THEN call 2 13 THEN RV32_IMAGE_STEPS_TAC exec (14--16) THEN call 3 17 THEN RV32_IMAGE_STEPS_TAC exec [18]
    else RV32_IMAGE_STEPS_TAC exec (1--3) THEN call 0 4 THEN RV32_IMAGE_STEPS_TAC exec (5--7) THEN call 1 8 THEN
    RV32_IMAGE_STEPS_TAC exec (9--10) THEN call 2 11 THEN RV32_IMAGE_STEPS_TAC exec (12--13) THEN call 3 14 THEN RV32_IMAGE_STEPS_TAC exec [15] in
  prove(stmt, EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC args THEN BETA_TAC THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
    MAP_EVERY (fun i -> ABBREV_TAC(mk_eq(local_ptr i,ptr i))) (0--3) THEN
    REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;C_ARGUMENTS] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(word len:int32=word 0 <=> len=0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `off+len<=200 ==> len<2 EXP 32`];ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];ALL_TAC] THEN
    ASM_CASES_TAC `len=0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_comb(rhs(concl th)) &&
        rator(rhs(concl th)) = `M:num->num` then
          SYM(REWRITE_RULE[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL] th)
        else th) THEN
      RV32_IMAGE_STEPS_TAC exec [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;MULT_CLAUSES;EXP;MOD_1;
        WORD_XOR_0;MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;APPEND;memaccess_inbounds_def;ALL] THEN
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      SUBGOAL_THEN `0<len` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN simulate THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;APPEND;GSYM APPEND_ASSOC] THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_KECCAKF1600X4_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_bytes false);;

let MLDSA_NATIVE_KECCAKF1600X4_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_bytes true);;
