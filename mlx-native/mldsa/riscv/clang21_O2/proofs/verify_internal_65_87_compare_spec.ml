(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_compare_spec.ml";;

(* A2 scans the challenge from the signature and S1 scans the digest.
   A3 stops the loop at q + len. For level 65 this is 16 bytes below p. *)
let mldsa_verify_internal_challenge_compare entry finish len poff qoff =
  let head = entry + 0x20 and n = mk_small_numeral in
  let at = vsubst [n entry,`entry:num`; n finish,`finish:num`; n head,`head:num`;
                   n len,`len:num`; n poff,`poff:num`; n qoff,`qoff:num`;
                   n (qoff + len),`endoff:num`] in
  let exec = MLDSA_SIGNING_EXEC ("verify_challenge_compare_" ^ string_of_int len)
               (entry,finish) in
  let loop = mldsa_pk_from_sk_compare head len `A2` `S1` `A3` `A1`
               [`PC`;`A2`;`S1`;`A4`;`A5`;`A1`;`A0`] in
  let limit = WORD_RULE (at
    `word_add (word_add sp (word qoff)) (word len):int32 = word_add sp (word endoff)`) in
  prove(at
   `!e pc sp p q x y.
      word_add sp (word poff) = p /\ word_add sp (word qoff) = q
      ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read S1 s = q /\
            (!i. i<len ==> read(memory :> bytes8(word_add p (word i))) s = x i) /\
            (!i. i<len ==> read(memory :> bytes8(word_add q (word i))) s = y i) /\
            read events s = e)
       (\s. read PC s = word(pc+finish) /\
            read S1 s = (if !i. i<len ==> x i = y i then word 0 else word 0xfffffffa) /\
            read events s = APPEND (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p q pc)) e /\
            memaccess_inbounds (ENUMERATEL len (mldsa_pk_from_sk_cmp_events head len p q pc))
              [p,len;q,len] [])
       (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;S1] ,, MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
   ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--8) THEN
   MP_TAC(REWRITE_RULE[limit] (SPECL
     [`e:(32 address_uarch_event)list`;`pc:num`;
      at `word_add sp (word poff):int32`;at `word_add sp (word qoff):int32`;
      `x:num->byte`;`y:num->byte`] loop)) THEN
   RISCV_BIGSTEP_TAC exec "s9" THEN
   MP_TAC(ISPEC `read A0 s9:int32` (MESON[] `!v:A. ?u. v=u`)) THEN
   DISCH_THEN(X_CHOOSE_TAC `u:int32`) THEN
   RV32_IMAGE_STEPS_TAC exec (10--20) THEN ENSURES_FINAL_STATE_TAC THEN
   ASM_SIMP_TAC[GSYM MLDSA_VERIFY_DIFF_ZERO; MLDSA_PK_FROM_SK_COMPARE_BOUNDS; LE_REFL] THEN
   SPEC_TAC(at `mldsa_verify_diff x y len`,`v:byte`) THEN SPEC_TAC(`u:int32`,`u:int32`) THEN
   REWRITE_TAC[ARITH_RULE `n<1 <=> n=0`; VAL_EQ_0] THEN BITBLAST_TAC);;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE_COMPARE  = assuming_proofs (fun () ->
  mldsa_verify_internal_challenge_compare 0xf8dc 0xf948 48 0x9860 0x9820);;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE_COMPARE  = assuming_proofs (fun () ->
  mldsa_verify_internal_challenge_compare 0x141e8 0x14254 64 0x10860 0x10820);;
