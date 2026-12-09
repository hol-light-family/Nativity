(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_retry_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

(* before and after are the instruction-level predicates of the status
   and retry test. J records additional state preserved by those few
   instructions, including the candidate signature and the caller's
   saved registers. The three pending triples cover entry through the
   first test, each subsequent attempt and the final cleanup. *)
let rv32_mldsa_decision_stages = new_definition
 `rv32_mldsa_decision_stages last before after R P Q frame <=>
    !si:riscvstate. P si ==> ?(J:num->riscvstate->bool) (evs:num->(32 address_uarch_event)list).
       (!i s t. J i s /\ R s t ==> J i t) /\
       ensures riscv (\s. s = si) (\s. before 0 (evs 0) s /\ J 0 s) (\s t. T) /\
       (!i. i < last ==> ensures riscv
          (\s. after i (evs i) s /\ J i s)
          (\s. before (SUC i) (evs(SUC i)) s /\ J (SUC i) s) (\s t. T)) /\
       ensures riscv (\s. after last (evs last) s /\ J last s)
          (\s. Q s /\ frame si s) (\s t. T)`;;

let MLDSA_SIGNING_COMPOSE_DECISIONS_STMT =
 `!last before after R P Q frame.
    (!i e. i <= last ==> ensures riscv (before i e) (after i e) R) /\
    rv32_mldsa_decision_stages last before after R P Q frame
    ==> ensures riscv P Q frame`;;

let MLDSA_SIGNING_COMPOSE_DECISIONS = assume_spec MLDSA_SIGNING_COMPOSE_DECISIONS_STMT;;

(* Use the actual aligned stack pointer, declassified rejection reason,
   input history, register frame and postcondition of each ELF test.
   The trace witness of the full signature call is selected before
   any message, secret key or coins, as in the public contract. *)
let mldsa_sign_larger_core name bound tag frame_bytes declass decision full =
  let args,eq = strip_forall(concl full) in
  let trace,run = dest_exists(rhs eq) in
  let inputs,imp = strip_forall run in
  let static,goal = dest_imp imp in
  let triple t = match strip_comb t with
    | op,[_;pre;post;frame] when name_of op = "ensures" -> pre,post,frame
    | _ -> failwith "expected signing triple" in
  let pre,post,frame = triple goal in
  let d = list_mk_comb(lhs(concl declass),[`\j. EL j (skl:byte list)`;
       `num_of_bytelist(rv32_mldsa_mu ext skl ml prel)`;`num_of_bytelist(rndl:byte list)`]) in
  let bound = mk_small_numeral bound and tag = mk_small_numeral tag in
  let last = list_mk_icomb "rv32_mldsa_sign_last" [bound;tag;d] in
  let i = `i:num` and history = `history:(32 address_uarch_event)list` in
  let bad = vsubst[d,`D:num->num#num#(num->int32)#(num->byte)`;tag,`tag:num`]
    `~(FST(SND((D:num->num#num#(num->int32)#(num->byte)) i)) = tag)` in
  let work = vsubst[mk_small_numeral frame_bytes,`b:num`]
                   `word_and (word_sub sp (word b):int32) (word 0xffffffe0)` in
  let step = SPECL [`pc:num`;i;bad;history;work] decision in
  let before,after,small = triple(rand(concl step)) in
  let composition = SPECL [last;list_mk_abs([i;history],before);list_mk_abs([i;history],after);
                            small;pre;post;frame] MLDSA_SIGNING_COMPOSE_DECISIONS in
  let tests,stages = dest_conj(lhand(concl composition)) in
  let properties = MP (SPECL [bound;tag;d] MLDSA_SIGN_LAST)
                      (EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool` `0` bound))) in
  let limit = CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF] properties) in
  let checked = prove(tests,
    REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC decision THEN
    REWRITE_TAC[MLD_MAX_SIGNING_ATTEMPTS_CLAUSES;MLDSA_SIGNING_BUF_ALIGNED] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC last THEN ASM_REWRITE_TAC[limit]) in
  let result = DISCH stages (MP composition (CONJ checked (ASSUME stages))) in
  let symbol = try mk_mconst(name,mldsa_sign_core_ty) with Failure _ -> mk_var(name,mldsa_sign_core_ty) in
  let premise = list_mk_comb(symbol,snd(strip_comb(lhs eq))) in
  let definition = new_definition(list_mk_forall(args,mk_eq(premise,
     mk_exists(trace,list_mk_forall(inputs,mk_imp(static,stages)))))) in
  let statement = mk_imp(lhs(snd(strip_forall(concl definition))),rhs eq) in
  let theorem = prove(list_mk_forall(args,statement),
    REPEAT GEN_TAC THEN REWRITE_TAC[definition] THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC result THEN ASM_SIMP_TAC[]) in
  definition,theorem,REWRITE_RULE[GSYM full] theorem;;

let rv32_mldsa65_core_stages,MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR,
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_STAGES  = assuming_proofs (fun () ->
  mldsa_sign_larger_core "rv32_mldsa65_core_stages" 13106 18 0x108a0 mld_sign_declass_65
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ATTEMPT_DECISION rv32_mldsa65_core_full);;

let rv32_mldsa87_core_stages,MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR,
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_STAGES  = assuming_proofs (fun () ->
  mldsa_sign_larger_core "rv32_mldsa87_core_stages" 9361 24 0x1a1a0 mld_sign_declass_87
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ATTEMPT_DECISION rv32_mldsa87_core_full);;
