(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_image_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_call_65_87_spec.ml";;

let mldsa_signing_wide_image_challenges entry ret polyoff coff tau clen sampler =
  let n = mk_small_numeral in
  let at = vsubst[n entry,`entry:num`;n ret,`ret:num`;n polyoff,`polyoff:num`;n coff,`coff:num`;
                  n tau,`tau:num`;n clen,`clen:num`] in
  prove
   (at `!mc mf rb ea el ev. memset_full_contract mf ea el ev ==>
      rv32_mldsa_wide_image_challenges entry ret polyoff coff tau clen mc mf rb ea el ev`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
      LABEL_TAC "sampler" (MATCH_MP (SPEC_ALL sampler) h)) THEN
    REWRITE_TAC[rv32_mldsa_wide_image_challenges;rv32_mldsa_sign_sampler_at] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "sampler" (MP_TAC o SPECL
      [at `word_add sp (word polyoff):int32`;at `word_add sp (word coff):int32`;
       `C:num`;`pc:num`;`sp:int32`;at `word(pc+ret):int32`;`mc:int32`;`rb:int32`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `delta:(32 address_uarch_event)list` (LABEL_TAC "call")) THEN
    EXISTS_TAC `delta:(32 address_uarch_event)list` THEN GEN_TAC THEN
    REMOVE_THEN "call" (MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM) o
                        SPEC `e:(32 address_uarch_event)list`) THEN
    GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MLDSA_SIGNING_65_IMAGE_CHALLENGES  = assuming_proofs (fun () ->
  mldsa_signing_wide_image_challenges (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820 49 48
    MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let mldsa_signing_discharge_wide_challenge provider wrapper =
  let args,_ = strip_forall(concl wrapper) in
  let call = SPECL args wrapper in
  let challenge,imports = partition
    (fun p -> name_of(fst(strip_comb p)) = "rv32_mldsa_wide_image_challenges")
    (conjuncts(lhand(concl call))) in
  let contract = match challenge with [p] -> p | _ -> failwith "expected one challenge assumption" in
  let premise = list_mk_conj imports in
  let facts = CONJUNCTS(ASSUME premise) in
  let bridge = PART_MATCH rand provider contract in
  let proved = MP bridge (find(fun h -> aconv(concl h)(lhand(concl bridge))) facts) in
  let rec supply t =
    if is_conj t then let a,b = dest_conj t in CONJ (supply a) (supply b)
    else find(fun h -> aconv(concl h)t)(proved::facts) in
  GENL args (DISCH premise (MP call (supply(lhand(concl call)))));;

let MLDSA_SIGNING_87_IMAGE_CHALLENGES  = assuming_proofs (fun () ->
  mldsa_signing_wide_image_challenges (layout "mldsa87_poly_challenge") 0x1348c 0x14120
    0x1a120 60 64
    MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
