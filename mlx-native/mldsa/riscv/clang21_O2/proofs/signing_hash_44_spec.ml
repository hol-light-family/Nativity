(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_absorb_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_finalize_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_squeeze32_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_hash.ml";;

let MLDSA_SIGNING_HASH64_STMT =
 `!xs. val(keccak_f1600(mld_shake256_state (LENGTH xs) (num_of_bytelist xs))) MOD 2 EXP 512 =
        num_of_bytelist(mldsa_h xs 64)`;;

let MLDSA_SIGNING_HASH64 = assume_spec MLDSA_SIGNING_HASH64_STMT;;

(* This length is used at every signing call to mld_H44. The image
   accepts three separately addressed strings. Only the 32-bit length
   of each input has to fit in a register. The concatenation can cross
   that boundary. Output can overlap any of the three strings. *)
let mldsa_signing_hash_image level entry second third =
  let compact = level = 87 in
  let locals,skip = if compact then 240,0 else 256,8 in
  let depth = 320+locals in
  let num = mk_small_numeral in
  let index n = if compact then n-2 else n in
  let state n = mk_var("s" ^ string_of_int(index n),`:riscvstate`) in
  let args = if compact then `\dst a (n:num) b (k:num) c (m:num). [dst:int32;a;word n;b;word k;c;word m]`
             else `\dst a (n:num) b (k:num) c (m:num). [dst:int32;word 64;a;word n;b;word k;c;word m]` in
  let at = vsubst[num entry,`entry:num`;num depth,`depth:num`;num(locals-skip),`wipe:num`;
                  args,mk_var("arguments",type_of args)] in
  prove
 (rhs(concl(DEPTH_CONV BETA_CONV (at `!mf ea el ev. memset_full_contract mf ea el ev ==>
   !dst a n b k c m pc cp rb stackpointer ra.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
    n < 2 EXP 32 /\ k < 2 EXP 32 /\ m < 2 EXP 32 /\
    ALLPAIRS nonoverlapping [word_sub stackpointer (word depth),depth] [a,n;b,k;c,m;dst,64] /\
    ALLPAIRS nonoverlapping [dst,64;word_sub stackpointer (word depth),depth] [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e x y z. LENGTH x = n /\ LENGTH y = k /\ LENGTH z = m ==>
       ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs)
                (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
             read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS (arguments dst a (n:num) b (k:num) c (m:num):int32 list) s /\
             read(memory :> bytes(a,n)) s = num_of_bytelist x /\
             read(memory :> bytes(b,k)) s = num_of_bytelist y /\
             read(memory :> bytes(c,m)) s = num_of_bytelist z /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\ read(memory :> bytes(dst,64)) s = num_of_bytelist(mldsa_h (APPEND x (APPEND y z)) 64) /\
             read(memory :> bytes(word_sub stackpointer (word wipe),208)) s = 0 /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [dst,64;a,n;b,k;c,m;word_sub stackpointer (word depth),depth;
                                       word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
                                      [dst,64;word_sub stackpointer (word depth),depth])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(dst,64);memory :> bytes(word_sub stackpointer (word depth),depth)])`))),
  let exec = MLDSA_SIGNING_EXEC ("mld_H" ^ string_of_int level) (entry,entry+(if compact then 252 else 264)) in
  let sp = `word_add base (word 320):int32` in
  let ctx = vsubst[num(320+skip),`k:num`] `word_add base (word k):int32` in
  let stack = map (WORD_RULE o vsubst[num depth,`depth:num`;num(locals-skip),`wipe:num`;
       num(320+skip),`ctx:num`;num skip,`skip:num`])
   [`word_sub (word_add base (word depth)) (word depth):int32 = base`;
    `word_sub (word_add base (word depth)) (word wipe):int32 = word_add base (word ctx)`;
    `word_sub (word_add base (word 320)) (word 320):int32 = base`;
    `word_sub (word_add base (word 320)) (word 16):int32 = word_add base (word 304)`;
    `word_add (word_add base (word 320)) (word skip):int32 = word_add base (word ctx)`] in
  let xs = `num_of_bytelist (x:byte list)` and ys = `num_of_bytelist (y:byte list)`
  and zs = `num_of_bytelist (z:byte list)` in
  let xyz = `APPEND (x:byte list) (APPEND y z)` in
  let ab = `num_of_bytelist x + 2 EXP (8*n) * num_of_bytelist y`
  and abc = `num_of_bytelist x + 2 EXP (8*n) * (num_of_bytelist y + 2 EXP (8*k) * num_of_bytelist z)` in
  let absorbed len num = list_mk_icomb "FST" [list_mk_icomb "mld_keccak_absorb"
        [`136`;`word 0:1600 word`;`0`;len;num]] in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let imports = [`val(cp:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let call label args n = MLDSA_SPONGE_CALL_TAC ~simps:(stack @ [KECCAK_READ_STATE;VAL_WORD_0;WORD_SUB_0]) exec label args (index n) in
  let jump n i = RV32_JALR_STEP_TAC exec (vsubst[mk_small_numeral n,`n:num`] `word(pc+n):int32`) (index i) in
  let steps first last = RV32_IMAGE_STEPS_TAC exec (index first--index last) in
  let clear_args = [`read events s`;ctx;`pc:num`;`cp:int32`;`rb:int32`;sp;`read RA s`] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h ->
    witness "init" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_INIT_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "release" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_SHAKE256_RELEASE_CLANG21_O2_IMAGE_SUBROUTINE_FULL) h) THEN
    witness "fill" (MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) h)) THEN
  witness "absorb" MLDSA_NATIVE_SHAKE256_ABSORB_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "second" second THEN witness "third" third THEN
  witness "finalize" MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  MAP_EVERY X_GEN_TAC [`dst:int32`;`a:int32`;`n:num`;`b:int32`;`k:num`;`c:int32`;`m:num`;`pc:num`;`cp:int32`;`rb:int32`] THEN
  WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  REWRITE_TAC(stack @ [ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`dst:int32`;ctx;`pc:num`;sp;vsubst[num(entry+(if compact then 180 else 188)),`off:num`] `word(pc+off):int32`] MLDSA_SHAKE256_SQUEEZE64) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC(stack @ [PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES]) THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(witness "squeeze")] THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `num_of_bytelist x < 2 EXP (8*n) /\ num_of_bytelist y < 2 EXP (8*k)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (MP_TAC o C SPEC NUM_OF_BYTELIST_BOUND) [`x:byte list`;`y:byte list`] THEN
    ASM_REWRITE_TAC[EXP_MULT;ARITH_RULE `2 EXP 8 = 256`] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `n MOD 136 < 136 /\ (n+k) MOD 136 < 136 /\ (n+k+m) MOD 136 <= 136` STRIP_ASSUME_TAC THENL
   [ARITH_TAC;ALL_TAC] THEN
  let append2 = SPECL [`n:num`;`k:num`;xs;ys] MLD_SHAKE256_ABSORB_APPEND
  and append3 = SPECL [`n:num`;`k:num`;`m:num`;xs;ys;zs] MLD_SHAKE256_ABSORB_APPEND3 in
  MP_TAC append2 THEN MP_TAC append3 THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "append3") THEN
  DISCH_THEN(LABEL_TAC "append2") THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports ([`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] @ (if compact then [] else [`S7`])) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
  SUBGOAL_THEN (mk_comb(`aligned 4:int32->bool`,ctx)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`aligned 16:int32->bool`,sp)) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec (1--index 20) THEN jump (layout "mldsa_shake256_init") 21 THEN
    call "init" clear_args 22 THEN
  MP_TAC(SPECL [state 22;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  steps 23 26 THEN jump (layout "mldsa_shake256_absorb") 27 THEN
  call "absorb" ([`read events s`;ctx;`a:int32`;`word 0:1600 word`;`0`;`n:num`;xs;`pc:num`] @ imports @ [sp;`read RA s`]) 28 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SHAKE256_ABSORB_POSITION]) THEN
  call "second" ([`read events s`;`b:int32`;`k:num`;absorbed `n:num` xs;`n MOD 136`;ys;`pc:num`] @ imports @ [sp]) 29 THEN
  USE_THEN "append2" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;MLDSA_SHAKE256_ABSORB_POSITION])) THEN
  call "third" ([`read events s`;`c:int32`;`m:num`;absorbed `n+k` ab;`(n+k) MOD 136`;zs;`pc:num`] @ imports @ [sp]) 30 THEN
  USE_THEN "append3" (fun h -> RULE_ASSUM_TAC(REWRITE_RULE[h;MLDSA_SHAKE256_ABSORB_POSITION])) THEN
  steps 31 33 THEN jump (layout "mldsa_shake256_finalize") 34 THEN
  call "finalize" ([`read events s`;ctx;absorbed `n+k+m` abc;`(n+k+m) MOD 136`;`pc:num`] @ imports @ [sp;`read RA s`]) 35 THEN
  steps 36 39 THEN jump (layout "mldsa_shake256_squeeze") 40 THEN
  RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (state 40) THEN
  USE_THEN "squeeze" (fun th -> FIRST_ASSUM(fun initial ->
    if is_eq(concl initial) && lhs(concl initial) = (vsubst[state 40,`s:riscvstate`] `read events s`) then
      MP_TAC(REWRITE_RULE[initial] (SPECL ([(vsubst[state 40,`s:riscvstate`] `read events s`);
        list_mk_icomb "mld_shake256_state" [`n+k+m`;abc]] @ imports) th))
    else failwith "squeeze input trace")) THEN
  REWRITE_TAC(stack @ [C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;
                        mld_shake256_state;MLDSA_SHAKE256_ABSORB_POSITION]) THEN
  RISCV_BIGSTEP_TAC exec (name_of(state 41)) THEN
  MP_TAC(SPEC xyz MLDSA_SIGNING_HASH64) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;NUM_OF_BYTELIST_APPEND;mld_shake256_state;MLDSA_SHAKE256_ABSORB_POSITION;
                  EXP_MULT;ARITH_RULE `2 EXP 8 = 256`] THEN DISCH_TAC THEN
  steps 42 43 THEN jump (layout "mldsa_shake256_release") 44 THEN call "release" clear_args 45 THEN
  steps 46 49 THEN jump (layout "plt_memset") 50 THEN
  MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;ctx;`word 0:int32`;`word 208:int32`;`read RA s`] (index 51) THEN
  MP_TAC(SPECL [state 51;ctx;`208`] MLDSA_SIGNING_ZERO_BYTES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  steps 52 (if compact then 61 else 62) THEN RULE_ASSUM_TAC(REWRITE_RULE(WORD_SUB_0::stack)) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC(stack @ [EXP_MULT;ARITH_RULE `2 EXP 8 = 256`]) THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_H44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_hash_image 44 (layout "mld_H44") MLDSA_SIGNING_H44_ABSORB2
    MLDSA_SIGNING_H44_ABSORB3);;
