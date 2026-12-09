(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "lib/riscv/calls.ml";;

(* The five saved words are addressed below the incoming stack pointer.
   The RNG buffer starts at the 32-byte-aligned local stack pointer.
   Deep calls grow down from that pointer. *)

let MLDSA_SIGNING_BUF_ALIGNED_STMT =
 `!x:int32. aligned 16 (word_and x (word 4294967264))`;;

let MLDSA_SIGNING_BUF_ALIGNED = assume_spec MLDSA_SIGNING_BUF_ALIGNED_STMT;;

let MLDSA_SIGNING_RND_BYTES_STMT =
 `!s:riscvstate a n. ?m:byte list.
     LENGTH m = n /\ read (memory :> bytes(a,n)) s = num_of_bytelist m`;;

let MLDSA_SIGNING_RND_BYTES = assume_spec MLDSA_SIGNING_RND_BYTES_STMT;;

let MLDSA_EXTMU_INIT_IMAGE_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun reg -> ENSURES_PRESERVED_TAC (name_of reg ^ "_init") reg)
            [`S0`; `S1`; `S2`; `S3`] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
   ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
      `val(mf:int32)`; `val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
    ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
  RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS;;

let MLDSA_EXTMU_INTRO_TAC frame =
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int32 = x`;
    WORD_RULE(vsubst[mk_small_numeral frame,`n:num`; mk_small_numeral(frame - 20),`ofs:num`]
      `word_sub (word_add x (word n)) (word 20):int32 = word_add x (word ofs)`)] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MLDSA_EXTMU_INIT_IMAGE_TAC THEN
  FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o
               MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_RANDOMBYTES) THEN
  SUBGOAL_THEN `aligned 16 (buf:int32)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `buf:int32`
     then SUBST1_TAC(SYM th) else failwith "buffer") THEN
    MATCH_ACCEPT_TAC MLDSA_SIGNING_BUF_ALIGNED; ALL_TAC];;

(* Call the theorem labelled label with the arguments args at step next. *)
(* The tactic side runs first on the hypotheses of the theorem.          *)
let MLDSA_SIGNING_CALL_TAC ?(simps=[]) ?(side=ALL_TAC) exec label args next =
  let s = mk_var("s" ^ string_of_int(next - 1),`:riscvstate`) in
  USE_THEN label (MP_TAC o REWRITE_RULE simps o SPECL (map (vsubst[s,`s:riscvstate`]) args)) THEN
  ANTS_TAC THENL
   [side THEN ASM_REWRITE_TAC[ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES; WORD_VAL] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int next);;

(* Resolve the guard of a simulated conditional branch using only public
   lengths and hash ID. Preserve the resulting PC and event equality. *)
let MLDSA_SIGNING_BRANCH_TAC =
  FIRST_ASSUM(fun th ->
    match concl th with
    | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),p),_)),r) when p = `PC` && is_cond r ->
        let c,_ = dest_cond r in
        let decide = ASM_REWRITE_TAC[word_ule; word_ult; VAL_WORD_0; WORD_EQ_0;
                          DIMINDEX_32] THEN CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN
                     ASM_REWRITE_TAC[] THEN TRY ASM_ARITH_TAC in
        (SUBGOAL_THEN c (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [decide THEN NO_TAC; ALL_TAC]) ORELSE
        (SUBGOAL_THEN (mk_neg c) (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [decide THEN NO_TAC; ALL_TAC])
    | _ -> failwith "branch") ORELSE ALL_TAC;;

let MLDSA_SIGNING_ZERO_BYTES_STMT =
 `!s:riscvstate a n. (!i. i < n ==> read (memory :> bytes8(word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`;;

let MLDSA_SIGNING_ZERO_BYTES = assume_spec MLDSA_SIGNING_ZERO_BYTES_STMT;;

(* The core has a null, zero-length prefix on this path. Discard its empty
   readable region before combining the core trace with the wrapper trace. *)
let MLDSA_SIGNING_TRIM_EMPTY_READS th =
  let f,args = strip_comb(concl th) in
  match args with [events;ranges;writes] when name_of f = "memaccess_inbounds" ->
    let rs,ty = dest_list ranges,type_of(hd(dest_list ranges)) in
    let kept = filter (fun r -> snd(dest_pair r) <> `0`) rs in
    if length kept = length rs then failwith "empty prefix" else
    let goal = list_mk_comb(f,[events;mk_list(kept,ty);writes]) in
    MP (prove(mk_imp(concl th,goal), MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
        REWRITE_TAC[ALL;EX;contained;CONTAINED_MODULO_TRIVIAL;CONTAINED_MODULO_REFL;LE_REFL])) th
  | _ -> failwith "trace bounds";;

(* Abstract the common incoming event suffix. The existential in the
   statement is outside cl, pl and e. HOL checks that none escapes. *)
let MLDSA_SIGNING_TRACE_TAC (asl,w) =
  let observed,app = dest_eq w in
  let delta,initial = rand(rator app),rand app in
  let prefix = rhs(concl(REWRITE_CONV[APPEND_NIL]
                  (vsubst [mk_list([],`:32 address_uarch_event`), initial] observed))) in
  let th = prove(mk_eq(observed,mk_binop (rator(rator app)) prefix initial),
                 REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]) in
  UNIFY_ACCEPT_TAC [delta] th (asl,w);;
