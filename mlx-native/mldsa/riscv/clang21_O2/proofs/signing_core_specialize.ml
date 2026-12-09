(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

(* Specialize the common pending core obligation to the public external-mu
   wrapper. The callee takes an empty prefix and copies exactly 64 bytes. *)
let mldsa_extmu_core_specialization core extmu_core =
  let symbol th = fst(strip_comb(lhs(concl(SPEC_ALL th)))) in
  let statement = vsubst[symbol core,mk_var("full",mldsa_sign_core_ty);
                         symbol extmu_core,mk_var("external_mu",mldsa_sign_core_ty)]
    `!depth mf mc mr ea el ev.
      (full:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev
      ==> (external_mu:num->int32->int32->int32->int32->num->num->bool) depth mf mc mr ea el ev` in
  prove(statement,
  REPEAT GEN_TAC THEN REWRITE_TAC[core; extmu_core] THEN
  DISCH_THEN(fun th -> let de = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN de (LABEL_TAC "core") th THEN
    let call = list_mk_comb(de,
      [`sig:int32`;`mu:int32`;`64`;`word 0:int32`;`0`;`sk:int32`;`coins:int32`;`word 1:int32`;
       `rho:num`;mk_var("dc", fst(dest_fun_ty(funpow 9 (snd o dest_fun_ty) (type_of de))));
       `pc:num`;`sp:int32`;`ra:int32`]) in
    let args = snd(strip_comb call) in
    EXISTS_TAC(list_mk_abs(map (fun i -> List.nth args i) [0;1;5;6;8;9;10;11;12], call))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  USE_THEN "core" (MP_TAC o SPECL [`e:(32 address_uarch_event)list`;`sig:int32`;`mu:int32`;`64`;
    `word 0:int32`;`0`;`coins:int32`;`sk:int32`;`word 1:int32`;`skl:byte list`;
    `mul:byte list`;`[]:byte list`;`rndl:byte list`;`pc:num`;`sp:int32`;`ra:int32`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LENGTH; ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES; NONOVERLAPPING_TRIVIAL] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `mldsa_slice 0 64 mul = mul` ASSUME_TAC THENL
   [REWRITE_TAC[mldsa_slice; ADD_CLAUSES] THEN
    FIRST_ASSUM(fun th -> if concl th = `LENGTH(mul:byte list) = 64` then
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th] else failwith "mu length") THEN
    REWRITE_TAC[LIST_OF_SEQ_EQ_SELF]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN
  ASM_REWRITE_TAC[rv32_mldsa_mu; WORD_REDUCE_CONV `(word 1:int32) = word 0`;
                  READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC (DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `e2:(32 address_uarch_event)list` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if name_of(fst(strip_comb(concl th))) = "memaccess_inbounds"
    then MP_TAC th else failwith "event bounds") THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
  REWRITE_TAC[ALL; EX; contained; CONTAINED_MODULO_REFL; CONTAINED_MODULO_TRIVIAL; LE_REFL]);;

let mldsa_extmu_full_from_core wrapper specialization =
  let th = SPEC_ALL wrapper and core = SPEC_ALL specialization in
  let a = mk_conj(lhand(concl core),rand(lhand(concl th))) in
  GEN_ALL(DISCH a (MATCH_MP th
    (CONJ (MATCH_MP core (CONJUNCT1(ASSUME a))) (CONJUNCT2(ASSUME a)))));;
