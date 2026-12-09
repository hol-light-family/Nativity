(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image.ml";;

let RISCV_PAGE_ALIGNED_PC = prove
 (`!pc. aligned 4096 (word pc:int32) ==> 4 divides pc`,
  REWRITE_TAC[ALIGNED_WORD] THEN
  MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]);;

(* Lift a leaf's ensures theorem to an image contract. The code theorem
   supplies its relocated entry PC and proves the leaf's loading premise.
   As in the Arm proofs, the image contract calls its bias pc and uses the
   leaf's variable names for the ABI arguments. Keep the import variables
   of the code theorem universally quantified in the image contract.

   For SAFE and FULL the witness takes the leaf's public arguments with
   the image bias in the PC position. Its body calls the leaf witness at
   the relocated entry. ENSURES_PRECONDITION_THM keeps the postcondition
   and frame identical after this specialization. *)

let RISCV_IMAGE_SUBROUTINE_TAC leaf code =
  let s = `s:riscvstate` and pc = `pc:num` in
  let loaded = SPEC_ALL (SPECL [s; pc] code) in
  let entry = rand(lhand(rand(concl loaded))) in
  let pre = ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_PRECONDITION_THM in
  let lift th =
    REWRITE_TAC[ALL; ALLPAIRS] THEN REPEAT STRIP_TAC THEN
    MP_TAC (INST [entry,pc] (SPEC_ALL th)) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL; ALLPAIRS] THEN REPEAT CONJ_TAC THEN
      REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP pre) THEN X_GEN_TAC s THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC loaded THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]] in
  if not (is_exists(concl leaf)) then lift leaf else
  let f = fst(dest_exists(concl leaf)) in
  X_CHOOSE_THEN f (fun th ->
    let call = find_term (fun t -> fst(strip_comb t) = f) (concl th) in
    let args = snd(strip_comb call) in
    EXISTS_TAC (list_mk_abs(args,subst [entry,pc] call)) THEN
    CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN lift th) leaf;;
