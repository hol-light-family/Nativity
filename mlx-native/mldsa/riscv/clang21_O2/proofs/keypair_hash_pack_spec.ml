(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/pack_sk_rho_key_tr_spec.ml";;

(* After compute_pack_t0_t1 the public key is complete. Hash the entire
   encoded key to tr and copy rho, K and tr into the private key prefix. *)
let mldsa_rv32_keypair_hash_pack level first hashcall packcall packentry pklen off pkreg pack =
  let num=mk_small_numeral and pc=`pc:num` in
  let addr p n=vsubst[p,`p:int32`;num n,`n:num`] `word_add p (word n):int32` in
  let ip n=vsubst[num n,`n:num`] `word(pc+n):int32` in
  let top=addr `base:int32` 560 and tr=addr `base:int32` (560+off)
  and rptr=addr `base:int32` (560+off+128) and kptr=addr `base:int32` (560+off+224) in
  let sub n=WORD_RULE(vsubst[top,`p:int32`;num n,`n:num`;addr `base:int32` (560-n),`q:int32`] `word_sub p (word n):int32=q`) in
  let tune=[sub 16;sub 560;WORD_ADD_0;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES] in
  let bind=vsubst[num pklen,`pklen:num`;num off,`off:num`;num(off+128),`ro:num`;num(off+224),`ko:num`;num first,`first:num`;
    num(packcall+4),`last:num`;pkreg,`pkreg:(riscvstate,int32)component`] in
  let stmt=bind `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pk sk pc sp. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     nonoverlapping (sk,128) (word_sub sp (word 560),560) /\ nonoverlapping (sk,128) (word_add sp (word off),256) /\
     ALLPAIRS nonoverlapping [sk,128;word_add sp (word off),64;word_sub sp (word 560),560] [word pc,libmldsa_size;ea,el;pk,pklen] ==>
     ?delta. !e mr B rho key. ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32))) /\
           read PC s=word(pc+first) /\ read SP s=sp /\ read S1 s=sk /\ read pkreg s=(pk:int32) /\
           read(memory :> bytes(pk,pklen)) s=B /\ read(memory :> bytes(word_add sp (word ro),32)) s=rho /\
           read(memory :> bytes(word_add sp (word ko),32)) s=key /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
      (\s. read PC s=word(pc+last) /\ read S3 s=word_add sp (word ko) /\ read S4 s=word_add sp (word off) /\
           read(memory :> bytes(sk,32)) s=rho /\ read(memory :> bytes(word_add sk (word 32),32)) s=key /\
           read(memory :> bytes(word_add sk (word 64),64)) s=num_of_bytelist(list_of_seq (mld_shake256_byte pklen B) 64) /\
           read events s=APPEND delta e /\ memaccess_inbounds delta
             [pk,pklen;sk,128;word_add sp (word off),256;word_sub sp (word 560),560;word(pc + rodata_mld_KeccakF_RoundConstants),192;
              word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
             [sk,128;word_add sp (word off),64;word_sub sp (word 560),560])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4] ,,
       MAYCHANGE [memory :> bytes(sk,128);memory :> bytes(word_add sp (word off),64);memory :> bytes(word_sub sp (word 560),560)])` in
  let ()=if frees stmt<>[] || type_vars_in_term stmt<>[] then failwith "open keypair hash statement" in
  let exec=MLDSA_SIGNING_EXEC ("keypair_hash_and_pack_"^string_of_int level) (first,packcall+4) in
  let hs=(hashcall-first)/4+1 and ps=(packcall-first)/4+2 in
  let witness name th=X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let value=bind `num_of_bytelist(list_of_seq (mld_shake256_byte pklen B) 64)` in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(mr:int32)`] in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (witness "pack" o MATCH_MP(SPEC_ALL pack))
    (witness "hash" o MATCH_MP(SPEC_ALL MLDSA_SHAKE256_SHORT_OUTPUT_IMAGE_FULL))) THEN
    MAP_EVERY X_GEN_TAC [`pk:int32`;`sk:int32`;pc] THEN WORD_FORALL_OFFSET_TAC 560 THEN X_GEN_TAC `base:int32` THEN
    REWRITE_TAC(tune@[ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports:imports [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--(hs-1)) THEN RV32_JALR_STEP_TAC exec (ip
      (layout "mldsa_shake256")) hs THEN
    MLDSA_SPONGE_CALL_TAC ~simps:tune exec "hash"
     [`read events s`;tr;`64`;`pk:int32`;num pklen;`B:num`;pc;hd imports;last imports;top;ip(hashcall+4)] (hs+1) THEN
    RULE_ASSUM_TAC(REWRITE_RULE tune) THEN RV32_IMAGE_STEPS_TAC exec ((hs+2)--(ps-1)) THEN RV32_JALR_STEP_TAC exec (ip packentry) ps THEN
    MLDSA_SPONGE_CALL_TAC ~simps:tune exec "pack" [`read events s`;`sk:int32`;rptr;tr;kptr;`rho:num`;value;`key:num`;
      pc;`mf:int32`;`mr:int32`;top;ip(packcall+4)] (ps+1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tune THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA44_KEYPAIR_HASH_PACK  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_hash_pack 44 0x9ad0 0x9b04 0x9b2c (layout "mldsa44_pack_sk_rho_key_tr")
    1312 0x1020 `S2`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA65_KEYPAIR_HASH_PACK  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_hash_pack 65 0xe458 0xe48c 0xe4b4 (layout "mldsa65_pack_sk_rho_key_tr")
    1952 0x1420 `S2`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA87_KEYPAIR_HASH_PACK  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_hash_pack 87 0x12d9c 0x12dd4 0x12dfc
    (layout "mldsa87_pack_sk_rho_key_tr") 2592 0x1c20 `S5`
  MLDSA_NATIVE_PACK_SK_RHO_KEY_TR_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
