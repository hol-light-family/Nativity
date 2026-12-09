(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "spec/fips202/properties/keccak_fips202.ml";;

(* The function at 0x48e0 inlines initialization, finalization, the
   squeeze loop and release. A positive output shorter than 136 bytes
   takes exactly one permutation and one extraction. The input and
   output may overlap: all input has been absorbed before extraction. *)
let mldsa_rv32_shake256_first_output_events = new_definition
 `mldsa_rv32_shake256_first_output_events fill absorb fx perm ext (dst:int32) (outlen:num) (src:int32) inlen pc stackpointer ra =
    let sp = word_sub stackpointer (word 240):int32 in
    let ip = \n. word(pc+n):int32 in
    let fill_pc = ip plt_memset and xor_pc = ip mldsa_keccakf1600_xor_bytes in
    let init = APPEND (fill pc sp (word 0:int32) (word 204:int32) (ip 0x4924))
       (CONS (EventJump(ip 0x4920,fill_pc,T))
         (MAP (\n. EventStore(word_add sp (word n),4)) [212;216;220;224;228;232;236])) in
    let absorbed = APPEND (absorb sp src 0 inlen pc sp (ip 0x4938))
       (CONS (EventJump(ip 0x4934,ip mldsa_shake256_absorb,T)) init) in
    let first_pad = APPEND (fx sp (word_add sp (word 211)) (inlen MOD 136) 1 pc (ip 0x4960))
       (APPEND [EventJump(ip 0x495c,xor_pc,T);EventStore(word_add sp (word 210),1);
                EventStore(word_add sp (word 211),1);EventLoad(word_add sp (word 200),4)] absorbed) in
    let padded = APPEND (fx sp (word_add sp (word 210)) 135 1 pc (ip 0x4978))
       (CONS (EventJump(ip 0x4974,xor_pc,T)) first_pad) in
    let permuted = APPEND (perm sp pc (word_sub sp (word 288)) (ip 0x49c8))
       (APPEND [EventJump(ip 0x49c4,ip mldsa_keccakf1600_permute,T);EventJump(ip 0x49b8,ip 0x49bc,F);
                EventJump(ip 0x498c,ip 0x49b8,T);EventJump(ip 0x4980,ip 0x4984,F);
                EventStore(word_add sp (word 200),4)] padded) in
    let squeezed = APPEND (ext sp dst 0 outlen pc (ip 0x49a8))
       (APPEND [EventJump(ip 0x49a4,ip mldsa_keccakf1600_extract_bytes,T);EventJump(ip 0x49d4,ip 0x4990,T)] permuted) in
    let released = APPEND (fill pc sp (word 0:int32) (word 208:int32) (ip 0x49f8))
       (APPEND [EventJump(ip 0x49f4,fill_pc,T);EventJump(ip 0x49b4,ip 0x49e0,T)] squeezed) in
    CONS (EventJump(ip 0x4a18,ra,T)) (APPEND
       (MAP (\n. EventLoad(word_add sp (word n),4)) [212;216;220;224;228;232;236]) released)`;;

let MLDSA_SHAKE256_ABSORB_POSITION_STMT =
 `!n M. SND(mld_keccak_absorb 136 (word 0) 0 n M) = n MOD 136`;;

let MLDSA_SHAKE256_ABSORB_POSITION = assume_spec MLDSA_SHAKE256_ABSORB_POSITION_STMT;;

let MLDSA_SHAKE256_PADDED_STATE_STMT =
 `!n M. mld_shake256_state n M =
      word_xor (word_xor (FST(mld_keccak_absorb 136 (word 0) 0 n M))
        (word(2 EXP (8*(n MOD 136))*31))) (word(2 EXP (8*135)*128))`;;

let MLDSA_SHAKE256_PADDED_STATE = assume_spec MLDSA_SHAKE256_PADDED_STATE_STMT;;

let MLDSA_SHAKE256_FIRST_OUTPUT_STMT =
 `!n M len. len<=136 ==> num_of_bytelist(list_of_seq (mld_shake256_byte n M) len) =
      val(keccak_f1600(mld_shake256_state n M)) MOD 2 EXP (8*len)`;;

let MLDSA_SHAKE256_FIRST_OUTPUT = assume_spec MLDSA_SHAKE256_FIRST_OUTPUT_STMT;;

let MLDSA_SHAKE_ZERO_CONTEXT_STMT =
 `!s:riscvstate sp. (!i. i<204 ==> read(memory :> bytes8(word_add sp (word i))) s = word 0)
    ==> read(memory :> bytes(sp,200)) s = 0 /\ read(memory :> bytes32(word_add sp (word 200))) s = word 0`;;

let MLDSA_SHAKE_ZERO_CONTEXT = assume_spec MLDSA_SHAKE_ZERO_CONTEXT_STMT;;

(* The absorb contract determines the reachable input lengths and the
   maximum stack depth. Squeezing the first partial output block always
   takes one further permutation. *)
let mldsa_rv32_shake256_first_output short_input absorb =
  let absorb_frame,input_limit = if short_input then 32,`136` else 320,`2 EXP 32` in
  let scratch = max 288 absorb_frame in
  let depth = scratch+240 in
  let num = mk_small_numeral in
  let bind = vsubst [num scratch,`scratch:num`;num depth,`depth:num`;input_limit,`limit:num`] in
  let addr k = if k=0 then `sp:int32` else vsubst[num k,`k:num`] `word_add sp (word k):int32` in
  let stack_sub a b = WORD_RULE(vsubst [addr a,`a:int32`;num b,`b:num`;addr(a-b),`c:int32`]
    `word_sub a (word b):int32 = c`) in
  let stack_rules = [stack_sub depth depth;stack_sub depth 240;stack_sub scratch 288;stack_sub scratch absorb_frame] in
  let exec = MLDSA_SIGNING_EXEC "mldsa_shake256" (layout_range "mldsa_shake256") in
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  let jump dest = RV32_JALR_STEP_TAC exec (vsubst [mk_small_numeral dest,`off:num`] `word(pc+off):int32`) in
  let regs = [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] in
  let imports = [`cp:num`;`val(mf:int32)`;`rb:num`] in
  let ctx = addr scratch in
  let enter n = RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS (mk_var("s"^string_of_int n,`:riscvstate`)) in
  let fill n = MLDSA_SIGNING_CALL_TAC exec "fill"
    [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] n in
  let xor n idx off byte state =
    let ptr = addr(scratch+idx) in
    let st = mk_var("s" ^ string_of_int(n-1),`:riscvstate`) in
    SUBGOAL_THEN (vsubst [ptr,`p:int32`;st,`s:riscvstate`;mk_small_numeral byte,`b:num`]
      `read(memory :> bytes(p,1)) s = b`) ASSUME_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BYTES8] THEN
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "fx"
      ([`read events s`;ctx;ptr;off;`1`;state;mk_small_numeral byte;`pc:num`;`read RA s`] @ imports) n in
  let absorbed = `FST(mld_keccak_absorb 136 (word 0) 0 inlen M)` in
  let padded = `word_xor (FST(mld_keccak_absorb 136 (word 0) 0 inlen M))
                 (word(2 EXP (8*(inlen MOD 136))*31))` in
  prove
   (bind `!mf ea el ev. memset_full_contract mf ea el ev
      ==> ?trace. !e dst outlen src inlen M pc cp rb stackpointer ra.
       aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ra /\ aligned 4 mf /\
       inlen<limit /\ 0<outlen /\ outlen<136 /\
       nonoverlapping (dst,outlen) (word_sub stackpointer (word depth),depth) /\
       nonoverlapping (src,inlen) (word_sub stackpointer (word depth),depth) /\
       ALLPAIRS nonoverlapping [dst,outlen;word_sub stackpointer (word depth),depth] [word pc,libmldsa_size;ea,el]
       ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
             read PC s = word(pc + mldsa_shake256) /\ read SP s = stackpointer /\ read RA s = ra /\
             C_ARGUMENTS [dst;word outlen;src;word inlen] s /\ read(memory :> bytes(src,inlen)) s = M /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\ read(memory :> bytes(dst,outlen)) s =
                num_of_bytelist(list_of_seq (mld_shake256_byte inlen M) outlen) /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace dst outlen src inlen pc stackpointer ra /\
                   memaccess_inbounds e2 [dst,outlen;src,inlen;word_sub stackpointer (word depth),depth;
                                          word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
                                         [dst,outlen;word_sub stackpointer (word depth),depth]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(dst,outlen);memory :> bytes(word_sub stackpointer (word depth),depth)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(witness "fill" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) THEN
    witness "absorb" absorb THEN
    witness "fx" MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "perm" MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    witness "ext" MLDSA_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let get n = find (fun v -> name_of v = n) (frees(concl(assoc n asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_shake256_first_output_events" (map get ["fill";"absorb";"fx";"perm";"ext"]))) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`dst:int32`;`outlen:num`;`src:int32`;
      `inlen:num`;`M:num`;`pc:num`;`cp:num`;`rb:num`] THEN WORD_FORALL_OFFSET_TAC depth THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC(stack_rules @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC ~imports regs THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN (vsubst [ctx,`ctx:int32`] `aligned 16 (ctx:int32) /\ aligned 4 ctx`) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `val(word outlen:int32) = outlen /\ ~(word outlen:int32 = word 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT;ARITH_RULE `outlen<136 ==> outlen<4294967296`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `inlen MOD 136+1<=200 /\ outlen<=200` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--16) THEN jump (layout "plt_memset") 17 THEN fill 18 THEN
    MP_TAC(SPECL [`s18:riscvstate`;ctx] MLDSA_SHAKE_ZERO_CONTEXT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RV32_IMAGE_STEPS_TAC exec (19--22) THEN jump (layout "mldsa_shake256_absorb") 23 THEN
      enter 23 THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[KECCAK_READ_STATE;ADD_CLAUSES;VAL_WORD_0] exec "absorb"
      ([`read events s`;ctx;`src:int32`;`word 0:1600 word`;`0`;`inlen:num`;`M:num`;`pc:num`] @ imports @
       [ctx;`read RA s`]) 24 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MLDSA_SHAKE256_ABSORB_POSITION;WORD_RULE
       (vsubst [ctx,`ctx:int32`;addr(scratch+200),`a:int32`] `word_add ctx (word 200):int32 = a`)]) THEN
    RV32_IMAGE_STEPS_TAC exec (25--33) THEN jump (layout "mldsa_keccakf1600_xor_bytes") 34
      THEN xor 35 211 `inlen MOD 136` 31 absorbed THEN
    RV32_IMAGE_STEPS_TAC exec (36--40) THEN jump (layout "mldsa_keccakf1600_xor_bytes") 41
      THEN xor 42 210 `135` 128 padded THEN
    RV32_IMAGE_STEPS_TAC exec (43--47) THEN RV32_IMAGE_STEPS_TAC exec [48;49;50;51] THEN
      jump (layout "mldsa_keccakf1600_permute") 52 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "perm"
      ([`read events s`;ctx;`mld_shake256_state inlen M`;`pc:num`] @ imports @ [ctx;`read RA s`]) 53 THENL
     [REWRITE_TAC[MLDSA_SHAKE256_PADDED_STATE] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (54--62) THEN jump (layout "mldsa_keccakf1600_extract_bytes") 63 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;EXP;DIV_1;ADD_CLAUSES] exec "ext"
      ([`read events s`;ctx;`dst:int32`;`0`;`outlen:num`;`keccak_f1600(mld_shake256_state inlen M)`;
        `pc:num`;`read RA s`] @ imports) 64 THEN
    RV32_IMAGE_STEPS_TAC exec (65--73) THEN jump (layout "plt_memset") 74 THEN fill 75 THEN
    RV32_IMAGE_STEPS_TAC exec (76--84) THEN RULE_ASSUM_TAC (REWRITE_RULE stack_rules) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[MLDSA_SHAKE256_FIRST_OUTPUT;ARITH_RULE `outlen<136 ==> outlen<=136`] THEN
    REWRITE_TAC(stack_rules @ [mldsa_rv32_shake256_first_output_events;LET_DEF;LET_END_DEF;
       MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
       GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;MAP;APPEND;GSYM APPEND_ASSOC]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SHAKE256_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_shake256_first_output true MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL);;
