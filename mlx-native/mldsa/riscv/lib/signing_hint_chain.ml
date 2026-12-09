(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* After the overflow branch the remaining indices contribute zero
   instructions and zero events. This permits induction over the fixed
   256 coefficient positions for both outcomes. *)
let MLDSA_SIGN_HINT_CHAIN = prove
 (`!rowinv C rs ws.
      ((=) subsumed C) /\ (C ,, C = C) /\
      (!i. i<256 ==> ?delta. !e. ensures riscv
         (\s. rowinv i s /\ read events s=e)
         (\s. rowinv (SUC i) s /\ read events s=APPEND delta e /\ memaccess_inbounds delta rs ws) C)
      ==> !n. n<=256 ==> ?delta. !e. ensures riscv
         (\s. rowinv 0 s /\ read events s=e)
         (\s. rowinv n s /\ read events s=APPEND delta e /\ memaccess_inbounds delta rs ws) C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `[]:(32 address_uarch_event)list` THEN GEN_TAC THEN
    REWRITE_TAC[APPEND;memaccess_inbounds_def;ALL] THEN MATCH_MP_TAC ENSURES_ALREADY THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ARITH_RULE `SUC n<=256 ==> n<=256` |> C MATCH_MP (ASSUME `SUC n<=256`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `prev:(32 address_uarch_event)list` (LABEL_TAC "prev")) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `next:(32 address_uarch_event)list` (LABEL_TAC "next")) THEN
    EXISTS_TAC `APPEND next prev:(32 address_uarch_event)list` THEN GEN_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `\s. (rowinv:num->riscvstate->bool) n s /\ read events s=APPEND prev e /\ memaccess_inbounds prev rs ws` THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `memaccess_inbounds (prev:(32 address_uarch_event)list) rs ws` THEN
    ASM_REWRITE_TAC[ENSURES_TRIVIAL;MEMACCESS_INBOUNDS_APPEND;GSYM APPEND_ASSOC]]);;
