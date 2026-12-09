(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_seed_44_spec.ml";;

(* Hash mu followed by the packed high bits of w. The three routines
   differ in their frame offsets, mu register, and absorption/output
   lengths. Each wipes the context before reusing it for the challenge. *)
let mldsa_signing_challenge_hash level entry target k rowlen ctlen ctxoff woff ctoff mureg squeeze =
  let n = mk_small_numeral in
  let p k = vsubst[n k,`k:num`] `word_add sp (word k):int32` in
  let ip k = vsubst[n k,`k:num`] `word(pc+k):int32` in
  let ctx = p ctxoff and packed = p woff and dst = p ctoff in
  let wlen = n(k*rowlen) and total = n(64+k*rowlen) in
  let sub = vsubst[n entry,`entry:num`;n target,`target:num`;n(entry+220),`next:num`;
    wlen,`wlen:num`;n k,`k:num`;n rowlen,`rowlen:num`;n ctlen,`ctlen:num`;
    n ctxoff,`ctxoff:num`;n ctoff,`dstoff:num`;n woff,`packedoff:num`;mureg,`mureg:(riscvstate,int32)component`] in
  let exec = MLDSA_SIGNING_EXEC ("sign_hash_challenge_" ^ string_of_int level) (entry,entry+220) in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let wsp = sub `num_of_bytelist(list_of_seq (w1:num->byte) wlen)` in
  let message = vsubst[wsp,`w:num`] `mu + 2 EXP 512 * w` in
  let absorb len data = list_mk_icomb "FST" [list_mk_icomb "mld_keccak_absorb" [`136`;`word 0:1600 word`;`0`;len;data]] in
  let arith = map ARITH_RULE [`8*64=512`;`64 MOD 136=64`;mk_eq(mk_binop `(+):num->num->num` `64` wlen,total);
    mk_eq(mk_binop `(MOD)` total `136`,n((64+k*rowlen) mod 136));
    sub `k*rowlen=wlen`;sub `ctlen<=136`;vsubst[n ctlen,`c:num`;n(8*ctlen),`bits:num`] `8*c=bits`] in
  let pos l = REWRITE_RULE arith (SPEC l MLDSA_SHAKE256_ABSORB_POSITION) in
  let jump va = RV32_JALR_STEP_TAC exec (ip va) in
  let call = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0;WORD_SUB_0] exec in
  let clear = [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;`sp:int32`;`read RA s`] in
  let call_absorb ptr st pos len data = call "absorb"
    ([`read events s`;ctx;ptr;st;pos;len;data;`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  prove(sub `!mf ea el ev. memset_full_contract mf ea el ev ==>
   !pc sp mup mc rb. aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 mf /\
    ALLPAIRS nonoverlapping [(word_add sp (word ctxoff)),208;(word_add sp (word dstoff)),ctlen;word_sub sp (word 320),320] [mup,64;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e mu w1. ensures riscv
         (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(rb:int32))) /\
              read PC s = word(pc+entry) /\ read SP s = sp /\ read mureg s = mup /\
              read(memory :> bytes(mup,64)) s = mu /\ read(memory :> bytes((word_add sp (word packedoff)),wlen)) s = num_of_bytelist(list_of_seq w1 wlen) /\
              read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
         (\s. read PC s = word(pc+target) /\ read RA s = word(pc+next) /\ C_ARGUMENTS [(word_add sp (word ctxoff));(word_add sp (word dstoff))] s /\
              read(memory :> bytes((word_add sp (word dstoff)),ctlen)) s = num_of_bytelist(list_of_seq (mld_sign_ctilde k rowlen mu w1) ctlen) /\
              read(memory :> bytes((word_add sp (word ctxoff)),208)) s = 0 /\ read events s = APPEND delta e /\
              memaccess_inbounds delta [mup,64;(word_add sp (word packedoff)),wlen;(word_add sp (word dstoff)),ctlen;(word_add sp (word ctxoff)),208;word_sub sp (word 320),320;
                     word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el] [(word_add sp (word dstoff)),ctlen;(word_add sp (word ctxoff)),208;word_sub sp (word 320),320])
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes((word_add sp (word dstoff)),ctlen);memory :> bytes((word_add sp (word ctxoff)),208);memory :> bytes(word_sub sp (word 320),320)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
      witness "init" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
      witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
      witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
    witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(SPECL [dst;ctx;`pc:num`;`sp:int32`;ip(entry+140)] squeeze) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness "squeeze")] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN (mk_comb(`aligned 4:int32->bool`,ctx)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    MP_TAC(ISPECL [`mup:int32`;`64`;`read memory(s0:riscvstate)`] READ_BYTES_BOUND) THEN
    ASM_REWRITE_TAC(GSYM READ_COMPONENT_COMPOSE::arith) THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE arith (SPECL [`64`;wlen;`mu:num`;wsp] MLD_SHAKE256_ABSORB_APPEND)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "join") THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN jump (layout "mldsa_shake256_init") 5 THEN call
      "init" clear 6 THEN
    MP_TAC(SPECL [`s6:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (7--12) THEN jump (layout "mldsa_shake256_absorb") 13 THEN
    call_absorb `mup:int32` `word 0:1600 word` `0` `64` `mu:num` 14 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[pos `64`]) THEN
    RV32_IMAGE_STEPS_TAC exec (15--22) THEN jump (layout "mldsa_shake256_absorb") 23 THEN
    call_absorb packed (absorb `64` `mu:num`) `64` wlen wsp 24 THEN
    USE_THEN "join" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th;pos total])) THEN
    RV32_IMAGE_STEPS_TAC exec (25--28) THEN jump (layout "mldsa_shake256_finalize") 29 THEN
    call "finalize" ([`read events s`;ctx;absorb total message;n((64+k*rowlen) mod 136);`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) 30 THEN
    RV32_IMAGE_STEPS_TAC exec (31--38) THEN jump (layout "mldsa_shake256_squeeze") 39 THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s39:riscvstate` THEN
    REMOVE_THEN "squeeze" (MP_TAC o SPECL ([`read events s39`;list_mk_icomb "mld_shake256_state" [total;message]] @ imports)) THEN
    ASM_REWRITE_TAC[KECCAK_READ_STATE;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_shake256_state;pos total] THEN
    RISCV_BIGSTEP_TAC exec "s40" THEN TRY(CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    RV32_IMAGE_STEPS_TAC exec (41--44) THEN jump (layout "mldsa_shake256_release") 45 THEN
      call "release" clear 46 THEN
    RV32_IMAGE_STEPS_TAC exec (47--52) THEN jump (layout "plt_memset") 53 THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] 54 THEN
    MP_TAC(SPECL [`s54:riscvstate`;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (55--61) THEN jump target 62 THEN
    RULE_ASSUM_TAC(SUBS [prove
      (`(sp:int32,0) = (word_add (word_sub sp (word 320)) (word 320),0)`,
       REWRITE_TAC[WORD_RULE `word_add (word_sub sp x) x:int32 = sp`])]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC(arith @ [mld_sign_ctilde;SYM(REWRITE_RULE (arith @ [mld_shake256_state;pos total])
      (SPECL [total;message;n ctlen] MLDSA_SHAKE256_FIRST_OUTPUT))]) THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_HASH_CHALLENGE_CALL  = assuming_proofs (fun () ->
  mldsa_signing_challenge_hash 44 0xa2d0 (layout "mldsa44_poly_challenge") 4 192 32 0x7520
    0x8920 0xac20 `S3`
    MLDSA_VERIFY_SHAKE256_SQUEEZE32);;
