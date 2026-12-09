(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_44_spec.ml";;

let rv32_mldsa_wide_response_bytes = new_definition
 `rv32_mldsa_wide_response_bytes k l clen cap sig c z x B s <=>
    read(memory :> bytes(sig,clen)) s=c /\
    (!row j. row<l /\ j<640 ==> read(memory :> bytes8(word_add (word_add sig (word(clen+640*row))) (word j))) s=
                                 mld_polyz_pack_19 (z row) j) /\
    (!j. j<cap+k ==> read(memory :> bytes8(word_add (word_add sig (word(clen+640*l))) (word j))) s=
                      mld_pack_hints cap k (mld_polyvec_make_hint_32 x B) j)`;;

let MLDSA_SIGN_WIDE_PACK_Z_ROW_STMT =
 `!z r j. j<640 ==> mld_polyz_pack_19 (mld_poly_of (mld_polyvec z) r) j = mld_polyz_pack_19 (z r) j`;;

let MLDSA_SIGN_WIDE_PACK_Z_ROW = assume_spec MLDSA_SIGN_WIDE_PACK_Z_ROW_STMT;;

let mldsa_sign_wide_encoding k l clen cap =
  let n=mk_small_numeral in
  let at=vsubst[n k,`k:num`;n l,`l:num`;n clen,`clen:num`;n cap,`cap:num`;n(clen+640*l),`hoff:num`;
    n(clen+640*l+cap+k),`sigbytes:num`;n(cap+k),`hintbytes:num`] in
  prove
 (at `!sig c z x B s. rv32_mldsa_wide_response_bytes k l clen cap sig (num_of_bytelist(list_of_seq c clen)) z x B s ==>
    read(memory :> bytes(sig,sigbytes)) s = num_of_bytelist(list_of_seq
       (\t. if t<clen then c t else if t<hoff then mld_polyvec_pack 640 mld_polyz_pack_19 (mld_polyvec z) (t-clen)
            else mld_pack_hints cap k (mld_polyvec_make_hint_32 x B) (t-hoff)) sigbytes)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_wide_response_bytes] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "h"))) THEN
  MATCH_MP_TAC (REWRITE_RULE[ARITH;WORD_ADD_0;ADD_CLAUSES;ETA_AX]
    (SPECL [`sig:int32`;n(clen+640*l+cap+k);n(clen+640*l+cap+k);`0`] MLDSA_SIGNING_SK_REGION)) THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN BETA_TAC THEN ASM_CASES_TAC (at `t<clen`) THEN ASM_REWRITE_TAC[] THENL
   [USE_THEN "c" (fun h->MP_TAC(SPECL[`sig:int32`;n clen;at `list_of_seq (c:num->byte) clen`;`s:riscvstate`] MLDSA_SIGNING_LIST_BYTES)) THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ];
    ALL_TAC] THEN
  ASM_CASES_TAC (at `t<hoff`) THEN ASM_REWRITE_TAC[] THENL
   [ABBREV_TAC (at `r=(t-clen) DIV 640`) THEN ABBREV_TAC (at `j=(t-clen) MOD 640`) THEN
    SUBGOAL_THEN (at `r<l /\ j<640 /\ clen+640*r+j=t`) STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["r";"j"] THEN MP_TAC(SPECL [at `t-clen`;`640`] DIVISION) THEN
      ASM_SIMP_TAC[RDIV_LT_EQ;ARITH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    USE_THEN "z" (fun th->ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;GSYM ADD_ASSOC;ASSUME (at `clen+640*r+j=t`)]
       (MATCH_MP (SPECL[`r:num`;`j:num`] th) (CONJ (ASSUME (at `(r:num)<l`)) (ASSUME (at `j<640`)))))) THEN
    ASM_SIMP_TAC[mld_polyvec_pack;MLDSA_SIGN_WIDE_PACK_Z_ROW];
    USE_THEN "h" (fun th->ACCEPT_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;
       MATCH_MP (ARITH_RULE (at `~(t<hoff) ==> hoff+(t-hoff)=t`)) (ASSUME (at `~(t<hoff)`))]
      (MATCH_MP (SPEC (at `t-hoff`) th) (MATCH_MP (ARITH_RULE (at `~(t<hoff) /\ t<sigbytes ==> t-hoff<hintbytes`))
       (CONJ (ASSUME (at `~(t<hoff)`)) (ASSUME (at `t<sigbytes`)))))))]);;

let MLDSA_SIGN65_RESPONSE_ENCODING  = assuming_proofs (fun () ->
  mldsa_sign_wide_encoding 6 5 48 55);;

let MLDSA_SIGN87_RESPONSE_ENCODING  = assuming_proofs (fun () ->
  mldsa_sign_wide_encoding 8 7 64 75);;
