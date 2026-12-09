(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_initial_loop_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/rej_uniform_pass_spec.ml";;

let MLDSA_UNIFORM_WORD_COUNT_STMT =
 `!off b n. off<=256 ==> val(word(mld_rej_uniform_ctr 256 off b n):int32) = mld_rej_uniform_ctr 256 off b n`;;

let MLDSA_UNIFORM_WORD_COUNT = assume_spec MLDSA_UNIFORM_WORD_COUNT_STMT;;

let MLDSA_UNIFORM_INITIAL_PREFIX_BOUND_STMT =
 `!b. 4 * LENGTH(mld_rej_uniform_list b (mld_rej_uniform_groups 256 0 b 840)) <= 1024`;;

let MLDSA_UNIFORM_INITIAL_PREFIX_BOUND = assume_spec MLDSA_UNIFORM_INITIAL_PREFIX_BOUND_STMT;;

(* The four counter and flag registers are live in the refill dispatcher.
   The delta may depend on the four public SHAKE128 streams. *)
let MLDSA_UNIFORM_4X_INITIAL_PASSES  = assuming_proofs (fun () ->
  let nums = map mk_small_numeral (0--3) in
  let out j = mk_comb(`a:num->int32`,j) and buf j = mk_comb(`B:num->num`,j) in
  let src j = vsubst[j,`j:num`] `word_add sp (word(864+864*j)):int32` in
  let wr = mk_list(map(fun j->mk_pair(out j,`1024`)) nums,`:int32#num`) in
  let ws = mk_list(map(fun j->vsubst[out j,`p:int32`] `memory :> bytes(p,1024)`)nums,`:((riscvstate,num)component)`) in
  let b j = mk_comb(`mldsa_rv32_buffer_byte`,buf j) in
  let count j = vsubst[b j,`b:num->byte`] `mld_rej_uniform_ctr 256 0 b 840` in
  let group j = vsubst[b j,`b:num->byte`] `mld_rej_uniform_groups 256 0 b 840` in
  let cnts = map2(fun r j->vsubst[r,`r:(riscvstate,int32)component`;count j,`c:num`] `read r (s:riscvstate) = word c:int32`)
    [`S10`;`S11`;`S6`;`S7`] nums in
  let flags = map2(fun r j->vsubst[r,`r:(riscvstate,int32)component`;count j,`c:num`]
    `read r (s:riscvstate) = word(bitval(c<256)):int32`) [`S1`;`S8`;`S4`] (butlast nums) in
  let bind = vsubst[mk_abs(`s:riscvstate`,list_mk_conj(cnts@flags)),`live:riscvstate->bool`;
    wr,`wr:(int32#num)list`;ws,`ws:((riscvstate,num)component)list`;mk_abs(`j:num`,group `j:num`),`g:num->num`] in
  let stmt = bind `
    aligned 4 (word pc:int32) /\ aligned 4 sp /\ (!j. j<4 ==> aligned 4 (a j)) /\
    PAIRWISE nonoverlapping wr /\ ALLPAIRS nonoverlapping wr [sp,4296;word pc,libmldsa_size] ==>
    ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s = word(pc+0x7474) /\ read SP s = sp /\ read S3 s = a 0 /\
         read S1 s = word_add sp (word 864) /\
         read(memory :> bytes32(word_add sp (word 44))) s = a 1 /\
         read(memory :> bytes32(word_add sp (word 48))) s = a 2 /\
         read(memory :> bytes32(word_add sp (word 52))) s = a 3 /\
         read(memory :> bytes32(word_add sp (word 56))) s = word_add sp (word 3456) /\
         (!j. j<4 ==> read(memory :> bytes(word_add sp (word(864+864*j)),840)) s = B j) /\
         read events s = e)
    (\s. read PC s = word(pc+0x7618) /\ live s /\ read S9 s = word_add sp (word 866) /\
         (!j. j<4 ==> let l=mld_rej_uniform_list (mldsa_rv32_buffer_byte (B j)) (g j) in
                      read(memory :> bytes(a j,4*LENGTH l)) s = num_of_wordlist l) /\
         read events s = APPEND delta e /\ memaccess_inbounds delta [sp,4296] wr)
    (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;S1;S4;S6;S7;S8;S9;S10;S11] ,,
     MAYCHANGE [events] ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt = list_mk_forall([`pc:num`;`sp:int32`;`a:num->int32`;`B:num->num`],stmt) in
  let simps = [LET_DEF;LET_END_DEF;MULT_CLAUSES;ADD_CLAUSES;SUB_0;WORD_ADD_0] in
  let sub k = WORD_RULE (vsubst[mk_small_numeral k,`k:num`;mk_small_numeral (864+k),`ofs:num`]
    `word_sub (word_add sp (word ofs)) (word k):int32 = word_add sp (word 864)`) in
  let ar = [sub 864;sub 1728;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] in
  let flat = DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let cv t = rhs(concl(flat t)) in
  let exec = MLDSA_SIGNING_EXEC "mldsa_uniform_4x_initial_passes" (0x7474,0x7618) in
  let local j = mk_var("p" ^ string_of_int j,`:int32`) in
  let call j n =
    let jn=el j nums in
    MLDSA_SIGNING_CALL_TAC ~simps:(simps@ar) exec (string_of_int j)
      ([`read events s`;`pc:num`;local j;cv(src jn)] @ (if j=0 then [] else [`0`]) @ [buf jn]) n THEN
    W(fun (_,w)->if is_eq w || is_conj w then REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) else ALL_TAC) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open four-pass theorem" in
  prove(stmt,REPEAT GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN
    MAP_EVERY (fun j -> ABBREV_TAC(mk_eq(local j,out(el j nums)))) (0--3) THEN
    REPEAT STRIP_TAC THEN META_EXISTS_TAC THEN GEN_TAC THEN CONV_TAC flat THEN REWRITE_TAC simps THEN
    MAP_EVERY (uncurry LABEL_TAC) (zip ["0";"1";"2";"3"] [MLDSA_UNIFORM_4X_INITIAL_BUFFER_0;MLDSA_UNIFORM_4X_INITIAL_BUFFER_1;
      MLDSA_UNIFORM_4X_INITIAL_BUFFER_2;MLDSA_UNIFORM_4X_INITIAL_BUFFER_3]) THEN
    MAP_EVERY (fun j -> ASSUME_TAC(SPEC (b(el j nums)) MLDSA_UNIFORM_INITIAL_PREFIX_BOUND)) (0--3) THEN
    MAP_EVERY (fun (j,k) -> let pre = vsubst[local j,`p:int32`;local k,`q:int32`;b(el j nums),`b:num->byte`]
      `nonoverlapping (p,4*LENGTH(mld_rej_uniform_list b (mld_rej_uniform_groups 256 0 b 840))) (q:int32,1024)` in
      SUBGOAL_THEN pre ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])
      [(0,1);(0,2);(0,3);(1,2);(1,3);(2,3)] THEN
    ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--7) THEN call 0 8 THEN
    RV32_IMAGE_STEPS_TAC exec (9--18) THEN call 1 19 THEN RV32_IMAGE_STEPS_TAC exec (20--26) THEN call 2 27 THEN
    RV32_IMAGE_STEPS_TAC exec (28--36) THEN call 3 37 THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[SIMP_RULE[LE_0] (SPEC `0` MLDSA_UNIFORM_WORD_COUNT);
      MESON[BITVAL_CLAUSES] `(if p then word 1 else word 0):int32 = word(bitval p)`] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
