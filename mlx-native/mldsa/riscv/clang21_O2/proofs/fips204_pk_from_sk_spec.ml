(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_errors.ml";;

(* The FIPS mathematics uses these register names as bound variables. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/lib/mldsa_native_fips204_pk_from_sk.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

let MLDSA_PK_FROM_SK_COLLECT_BYTES_STMT =
 `!pk n f ok s:riscvstate.
    (!j. j<n ==> read(memory :> bytes8(word_add pk (word j))) s=(if ok then f j else word 0)) ==>
    read(memory :> bytes(pk,n)) s=(if ok then num_of_bytelist(list_of_seq f n) else 0)`;;

let MLDSA_PK_FROM_SK_COLLECT_BYTES = assume_spec MLDSA_PK_FROM_SK_COLLECT_BYTES_STMT;;

let mldsa_pk_from_sk_fips_tac correct bridge =
  REPEAT GEN_TAC THEN DISCH_THEN(fun h->LABEL_TAC "native" (MATCH_MP(SPEC_ALL(MLD_FIPS204_DISCHARGE correct)) h)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th->if lhs(concl th)=`LENGTH(skl:byte list)` then
    ASSUME_TAC(REWRITE_RULE[th](ISPEC `skl:byte list` LIST_OF_SEQ_EQ_SELF)) else failwith "encoded key length") THEN
  REMOVE_THEN "native" (MP_TAC o SPECL[`pk:int32`;`sk:int32`;`\i. EL i (skl:byte list)`;`pc:num`;`stackpointer:int32`;`ra:int32`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o MATCH_MP ENSURES_MONO_ALL) THEN REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `s:riscvstate` THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8] THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ETA_AX] o MATCH_MP MLDSA_PK_FROM_SK_COLLECT_BYTES) THEN
    MP_TAC(SPEC `\j. EL j (skl:byte list)` bridge) THEN ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(fun h->PURE_REWRITE_TAC[GSYM(CONJUNCT2 h)] THEN PURE_REWRITE_TAC[GSYM(CONJUNCT1 h)]) THEN
    ASM_REWRITE_TAC[MLD_OK;MLD_ERR_INVALID_KEY;ETA_AX] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)];;
