(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/uniform_4x_refill_passes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/uniform_stream_spec.ml";;

let MLDSA_UNIFORM_REFILL_BOUND_STMT =
 `!off b. off<=256 ==> 4*off+4*LENGTH(mld_rej_uniform_list b (mld_rej_uniform_groups 256 off b 168))<=1024`;;

let MLDSA_UNIFORM_REFILL_BOUND = assume_spec MLDSA_UNIFORM_REFILL_BOUND_STMT;;

(* Connect the four independently selected lanes after squeezeblocks.
   The tail at 0x7810 inspects the resulting four counts. Inactive lanes
   contribute zero writable bytes. *)
let MLDSA_UNIFORM_4X_REFILL_PASSES  = assuming_proofs (fun () ->
  let num = mk_small_numeral and s = `s:riscvstate` in
  let inds = 0--3 and ptr = `a:num->int32` and counts = `c:num->num` and buffers = `B:num->num` in
  let get f j = mk_comb(f,num j) in
  let base j = get ptr j and cnt j = get counts j and buf j = get buffers j in
  let reg r = list_mk_icomb "read" [r;s] in
  let cword c = mk_icomb(`word:num->int32`,c) in
  let countout j = vsubst[cnt j,`off:num`;buf j,`v:num`] `mld_rej_uniform_ctr 256 off (mldsa_rv32_buffer_byte v) 168` in
  let ctrs f = map2(fun r j->mk_eq(reg r,cword(f j))) [`S10`;`S11`;`S6`;`S7`] inds in
  let flag j = vsubst[cnt j,`off:num`] `word(bitval(off<256)):int32` in
  let flags = map2(fun r j ->mk_eq(reg r,flag j)) [`S1`;`S8`;`S4`] (0--2) in
  let p j = mk_var("p" ^ string_of_int j,`:int32`) and c j = mk_var("c" ^ string_of_int j,`:num`) in
  let dst j = vsubst[base j,`p:int32`;cnt j,`off:num`] `word_add p (word(4*off)):int32` in
  let len j = vsubst[cnt j,`off:num`] `4*(256-off)` in
  let regions = mk_list(map(fun j -> mk_pair(base j,`1024`))inds,`:int32#num`) in
  let wr = mk_list(map(fun j -> mk_pair(dst j,len j))inds,`:int32#num`) in
  let ws = mk_list(map(fun j -> vsubst[dst j,`p:int32`;len j,`n:num`] `memory :> bytes(p,n)`) inds,`:((riscvstate,num)component)`) in
  let bind = vsubst[regions,`rs:(int32#num)list`;wr,`wr:(int32#num)list`;ws,`ws:((riscvstate,num)component)list`;
    mk_abs(s,list_mk_conj(ctrs cnt@flags)),`live:riscvstate->bool`;
    mk_abs(s,list_mk_conj(ctrs countout)),`result:riscvstate->bool`] in
  let stmt = bind `aligned 4 (word pc:int32) /\ aligned 4 sp /\ (!j. j<4 ==> aligned 4 (a j) /\ c j<=256) /\
    PAIRWISE nonoverlapping rs /\ ALLPAIRS nonoverlapping rs [sp,4296;word pc,libmldsa_size] ==>
    ?delta. !e. ensures riscv
    (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
         read PC s = word(pc+0x7680) /\ read SP s = sp /\ live s /\ read S2 s = word 8380416 /\
         read S3 s = word 165 /\ read S5 s = word 256 /\ read S9 s = word_add sp (word 866) /\
         (!j. j<4 ==> read(memory :> bytes32(word_add sp (word(40+4*j)))) s = a j) /\
         read(memory :> bytes32(word_add sp (word 56))) s = word_add sp (word 3456) /\
         read(memory :> bytes32(word_add sp (word 32))) s = word_add sp (word 3457) /\
         read(memory :> bytes32(word_add sp (word 36))) s = word_add sp (word 3458) /\
         read(memory :> bytes32(word_add sp (word 60))) s = (word(bitval(c 3<256)):int32) /\
         (!j. j<4 ==> read(memory :> bytes(word_add sp (word(864+864*j)),168)) s = B j) /\
         read events s = e)
    (\s. read PC s = word(pc+0x7810) /\ result s /\
         (!j. j<4 ==> let b=mldsa_rv32_buffer_byte(B j) in let l=mld_rej_uniform_list b (mld_rej_uniform_groups 256 (c j) b 168) in
           read(memory :> bytes(word_add (a j) (word(4*c j)),4*LENGTH l)) s = num_of_wordlist l) /\
         read events s = APPEND delta e /\ memaccess_inbounds delta [sp,4296] wr)
    (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T2;T3;S10;S11;S6;S7] ,,
     MAYCHANGE [events] ,, MAYCHANGE (ws:((riscvstate,num)component)list))` in
  let stmt = list_mk_forall([`pc:num`;`sp:int32`;ptr;counts;buffers],stmt) in
  let () = if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open refill dispatcher" in
  let lanes = [MLDSA_UNIFORM_4X_REFILL_LANE_0;MLDSA_UNIFORM_4X_REFILL_LANE_1;MLDSA_UNIFORM_4X_REFILL_LANE_2;MLDSA_UNIFORM_4X_REFILL_LANE_3] in
  let exec=MLDSA_SIGNING_EXEC "mldsa_poly_uniform_4x_refill" (0x7680,0x7810) in
  let flat=DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let sub j = SPECL ([`pc:num`;`sp:int32`;p j;c j;buf j]@(if j=0 then map p [1;2;3] else [])) (el j lanes) in
  let prepare j = MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF](sub j)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN (mk_var("d" ^ string_of_int j,`:(32 address_uarch_event)list`)) (LABEL_TAC(string_of_int j))) in
  let call j = let st=mk_var("s" ^ string_of_int j,`:riscvstate`) in
    REMOVE_THEN (string_of_int j) (MP_TAC o SPEC (list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st])) THEN
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(j+1)) in
  prove(stmt,REPEAT GEN_TAC THEN CONV_TAC flat THEN
    REWRITE_TAC[ALL;PAIRWISE;ALLPAIRS;NONOVERLAPPING_CLAUSES;LET_DEF;LET_END_DEF] THEN
    MAP_EVERY (fun j->ABBREV_TAC(mk_eq(p j,base j)) THEN ABBREV_TAC(mk_eq(c j,cnt j))) inds THEN
    STRIP_TAC THEN
    MAP_EVERY (fun j -> MP_TAC(SPECL[c j;mk_comb(`mldsa_rv32_buffer_byte`,buf j)] MLDSA_UNIFORM_REFILL_BOUND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC) inds THEN
    MAP_EVERY (fun j -> SUBGOAL_THEN (vsubst[c j,`off:num`] `4*off+4*(256-off)<=1024`)
      ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC]) inds THEN
    MAP_EVERY (fun (j,k) -> let t = vsubst[p j,`p:int32`;p k,`q:int32`;c j,`off:num`;c k,`next:num`;
      mk_comb(`mldsa_rv32_buffer_byte`,buf j),`b:num->byte`]
      `nonoverlapping (word_add p (word(4*off)):int32,4*LENGTH(mld_rej_uniform_list b (mld_rej_uniform_groups 256 off b 168)))
                      (word_add q (word(4*next)),4*(256-next))` in
      SUBGOAL_THEN t ASSUME_TAC THENL [NONOVERLAPPING_TAC;ALL_TAC])
      [(0,1);(0,2);(0,3);(1,2);(1,3);(2,3)] THEN
    MAP_EVERY prepare inds THEN META_EXISTS_TAC THEN GEN_TAC THEN
    ENSURES_INIT_TAC "s0" THEN MAP_EVERY call inds THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;
