(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

(* The three absorbs in the signing routine derive rho'' from the
   32-byte key, the 32 caller-supplied coins and the 64-byte mu. The
   next call expands the matrix from rho, at a separate address. *)
let mldsa_signing_mask_seed name entry matpc matoff rhooff mureg ~after ~clobbers sites =
  let n=mk_small_numeral and lastpc=last sites+4 in
  let (reg1,v1),(reg2,v2)=after in
  let at tm=rhs(concl(DEPTH_CONV BETA_CONV(vsubst[n entry,`entry:num`;n matpc,`matpc:num`;n lastpc,`lastpc:num`;
    n matoff,`matofs:num`;n rhooff,`rhoofs:num`;n(rhooff+96),`keyofs:num`;n(rhooff+128),`muofs:num`;n(rhooff+192),`seedofs:num`;
    mureg,`mureg:(riscvstate,int32)component`;reg1,`reg1:(riscvstate,int32)component`;reg2,`reg2:(riscvstate,int32)component`;
    v1,`v1:int32->int32->int32`;v2,`v2:int32->int32->int32`;mk_list(clobbers,type_of `S2`),mk_var("regs",mk_type("list",[type_of `S2`]))] tm))) in
  prove (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
   !pc sp coins mc rb. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
     aligned 16 sp /\ aligned 4 mf /\
     ALLPAIRS nonoverlapping [word_add sp (word matofs),208;word_add sp (word seedofs),64;
                              word_sub sp (word 320),320] [coins,32;word pc,libmldsa_size;ea,el]
     ==> ?delta. !e key rnd mu.
       ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read mureg s = word_add sp (word muofs) /\
             read S4 s = coins /\ read S5 s = word_add sp (word keyofs) /\
             read(memory :> bytes(word_add sp (word keyofs),32)) s = num_of_bytelist(list_of_seq key 32) /\
             read(memory :> bytes(coins,32)) s = rnd /\ read(memory :> bytes(word_add sp (word muofs),64)) s = mu /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+matpc) /\ read RA s = word(pc+lastpc) /\
             C_ARGUMENTS [word_add sp (word matofs);word_add sp (word rhoofs)] s /\
             read S2 s = word_add sp (word matofs) /\ read reg1 s = (v1 sp coins:int32) /\
             read reg2 s = (v2 sp coins:int32) /\
             read(memory :> bytes(word_add sp (word seedofs),64)) s = mld_sign_rhoprime key rnd mu /\
             read(memory :> bytes(word_add sp (word matofs),208)) s = 0 /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [word_add sp (word keyofs),32;coins,32;word_add sp (word muofs),64;
                  word_add sp (word seedofs),64;word_add sp (word matofs),208;word_sub sp (word 320),320;
                  word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
                [word_add sp (word seedofs),64;word_add sp (word matofs),208;word_sub sp (word 320),320])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
         MAYCHANGE [memory :> bytes(word_add sp (word seedofs),64);memory :> bytes(word_add sp (word matofs),208);
                    memory :> bytes(word_sub sp (word 320),320)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry,lastpc) in
  let imports = [`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let ctx = at `word_add sp (word matofs):int32` and dst = at `word_add sp (word seedofs):int32` in
  let key = `num_of_bytelist(list_of_seq (key:num->byte) 32)` in
  let keyrnd = vsubst[key,`keynum:num`] `keynum + 2 EXP 256 * rnd` in
  let message = vsubst[key,`keynum:num`] `keynum + 2 EXP 256 * (rnd + 2 EXP 256 * mu)` in
  let absorb len data = list_mk_icomb "FST" [list_mk_icomb "mld_keccak_absorb" [`136`;`word 0:1600 word`;`0`;len;data]] in
  let normalized = map ARITH_RULE [`8*32=256`;`8*64=512`;`32 MOD 136=32`;`64 MOD 136=64`;
                                   `128 MOD 136=128`;`32+32=64`;`32+(32+64)=128`] in
  let simplify = REWRITE_RULE normalized in
  let pos n = simplify (SPEC (mk_small_numeral n) MLDSA_SHAKE256_ABSORB_POSITION) in
  let call = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;VAL_WORD_0;WORD_SUB_0] exec in
  let jump k = RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral k,`k:num`] `word(pc+k):int32`) in
  let step j=1+j+(el j sites-entry)/4 in
  let go j target=RV32_IMAGE_STEPS_TAC exec ((if j=0 then 1 else step(j-1)+2)--(step j-1)) THEN jump target (step j) in
  let state ix=mk_var("s"^string_of_int ix,`:riscvstate`) in
  let clear_args = [`read events s`;ctx;`pc:num`;`mc:int32`;`rb:int32`;`sp:int32`;`read RA s`] in
  let digest = list_mk_icomb "mld_shake256_state" [`128`;message] in
  let call_absorb step ptr s pos len dat =
    call "absorb" ([`read events s`;ctx;ptr;s;pos;len;dat;`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) step in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "init" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [dst;ctx;`pc:num`;`sp:int32`;vsubst[n(el 5 sites+4),`ofs:num`] `word(pc+ofs):int32`] MLDSA_SHAKE256_SQUEEZE64) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness "squeeze")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports [] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN (mk_comb(`aligned 4:int32->bool`,ctx)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  SUBGOAL_THEN (vsubst[key,`keynum:num`] `keynum < 2 EXP 256 /\ rnd < 2 EXP 256`) STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`coins:int32`;`32`;`read memory (s0:riscvstate)`] READ_BYTES_BOUND) THEN
    MP_TAC(SPEC `list_of_seq (key:num->byte) 32` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;LENGTH_LIST_OF_SEQ] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(simplify (SPECL [`32`;`32`;key;`rnd:num`] MLD_SHAKE256_ABSORB_APPEND)) THEN
  MP_TAC(simplify (SPECL [`32`;`32`;`64`;key;`rnd:num`;`mu:num`] MLD_SHAKE256_ABSORB_APPEND3)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "append3") THEN DISCH_THEN(LABEL_TAC "append2") THEN
  go 0 (layout "mldsa_shake256_init") THEN call "init" clear_args (step 0+1) THEN
  MP_TAC(SPECL [state(step 0+1);ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  go 1 (layout "mldsa_shake256_absorb") THEN
  call_absorb (step 1+1) (at `word_add sp (word keyofs):int32`) `word 0:1600 word` `0` `32` key THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pos 32]) THEN
  go 2 (layout "mldsa_shake256_absorb") THEN
  call_absorb (step 2+1) `coins:int32` (absorb `32` key) `32` `32` `rnd:num` THEN
  USE_THEN "append2" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;pos 64])) THEN
  go 3 (layout "mldsa_shake256_absorb") THEN
  call_absorb (step 3+1) (at `word_add sp (word muofs):int32`) (absorb `64` keyrnd) `64` `64` `mu:num` THEN
  USE_THEN "append3" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;pos 128])) THEN
  go 4 (layout "mldsa_shake256_finalize") THEN
  call "finalize" ([`read events s`;ctx;absorb `128` message;`128`;`pc:num`] @ imports @ [`sp:int32`;`read RA s`]) (step 4+1) THEN
  go 5 (layout "mldsa_shake256_squeeze") THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state(step 5)) THEN
  REMOVE_THEN "squeeze" (MP_TAC o SPECL ([mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state(step 5));digest] @ imports)) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;mld_shake256_state;pos 128] THEN
  RISCV_BIGSTEP_TAC exec (name_of(state(step 5+1))) THEN TRY (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  go 6 (layout "mldsa_shake256_release") THEN call "release" clear_args (step 6+1) THEN
  go 7 (layout "plt_memset") THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] (step 7+1) THEN
  MP_TAC(SPECL [state(step 7+1);ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  go 8 matpc THEN
  RULE_ASSUM_TAC(SUBS [prove
    (`(sp:int32,0) = (word_add (word_sub sp (word 320)) (word 320),0)`,
     REWRITE_TAC[WORD_RULE `word_add (word_sub sp x) x:int32 = sp`])]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_sub sp (word 0):int32 = word_add (word_sub sp (word 320)) (word 320)`;
    WORD_RULE `word_sub sp (word 16):int32 = word_add (word_sub sp (word 320)) (word 304)`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sign_rhoprime;SYM(REWRITE_RULE
    [ARITH_RULE `64<=136`;ARITH_RULE `8*64=512`;mld_shake256_state;pos 128]
    (SPECL [`128`;message;`64`] MLDSA_SHAKE256_FIRST_OUTPUT))] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_mask_seed "signature_44_mask_seed" 0xa0ac
    (layout "mldsa44_polyvec_matrix_expand_eager") 0x3020 0x7020 `S3`
    ~after:((`S4`,`\sp (coins:int32). word_add sp (word 0x70e0):int32`),
            (`S8`,`\sp (coins:int32). word_add sp (word 0xac3c):int32`)) ~clobbers:[`S2`;`S4`;`S8`]
    [0xa0d4;0xa0f0;0xa10c;0xa128;0xa13c;0xa164;0xa178;0xa194;0xa1b4]);;
