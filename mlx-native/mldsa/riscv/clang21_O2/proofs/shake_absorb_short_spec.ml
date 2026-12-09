(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_fips202.ml";;

(* The message fits strictly before the block boundary. This includes
   the 34-byte seed || k || l absorbed by all three keypair functions. *)
let MLDSA_RV32_ABSORB_SHORT_STMT =
 `!rate pos len M (S:1600 word).
      pos+len<rate /\ M < 2 EXP (8*len)
      ==> mld_keccak_absorb rate S pos len M =
           (word_xor S (word(2 EXP (8*pos)*M)),pos+len)`;;

let MLDSA_RV32_ABSORB_SHORT = assume_spec MLDSA_RV32_ABSORB_SHORT_STMT;;

let mldsa_rv32_absorb_short_events = new_definition
 `mldsa_rv32_absorb_short_events entry fx (ctx:int32) src pos len pc stackpointer ra =
   let sp = word_sub stackpointer (word 32) in
   let ip = \n. word(pc+(entry+n)):int32 in
   APPEND (CONS (EventJump(ip 228,ra,T)) (APPEND
     (MAP (\n. EventLoad(word_add sp (word n),4)) [4;8;12;16;20;24;28])
     [EventStore(word_add ctx (word 200),4)]))
   (APPEND (fx ctx src pos len pc (ip 188))
     (APPEND [EventJump(ip 184,word(pc + mldsa_keccakf1600_xor_bytes),T); EventJump(ip 56,ip 164,T);
       EventLoad(word_add ctx (word 200),4)]
      (MAP (\n. EventStore(word_add sp (word n),4)) [4;8;12;16;20;24;28])))`;;

let mldsa_rv32_absorb_short name entry rate =
  let num = mk_small_numeral in
  let stmt = vsubst [num entry,`entry:num`;num rate,`rate:num`]
   `?trace. !e ctx src (S:1600 word) pos len M pc cp ms rb stackpointer ra.
       aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ctx /\ aligned 4 ra /\ pos+len<rate /\
       nonoverlapping (ctx,204) (word_sub stackpointer (word 32),32) /\
       ALLPAIRS nonoverlapping [ctx,204;word_sub stackpointer (word 32),32] [word pc,libmldsa_size;src,len]
       ==> ensures riscv
         (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
              read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
              C_ARGUMENTS [ctx;src;word len] s /\ read(memory :> wbytes ctx) s = S /\
              read(memory :> bytes32(word_add ctx (word 200))) s = word pos /\
              read(memory :> bytes(src,len)) s = M /\ read events s = e)
         (\s. read PC s = ra /\
              read(memory :> wbytes ctx) s = FST(mld_keccak_absorb rate S pos len M) /\
              read(memory :> bytes32(word_add ctx (word 200))) s = word(SND(mld_keccak_absorb rate S pos len M)) /\
              (?e2. read events s = APPEND e2 e /\ e2 = trace ctx src pos len pc stackpointer ra /\
                    memaccess_inbounds e2 [ctx,204;src,len;word_sub stackpointer (word 32),32]
                                          [ctx,204;word_sub stackpointer (word 32),32]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(ctx,204);memory :> bytes(word_sub stackpointer (word 32),32)])` in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+232) in
  let bound tm = vsubst [num rate,`rate:num`] tm in
  prove(stmt,
    X_CHOOSE_THEN (mk_var("fx",type_of(fst(dest_exists(concl MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL)))))
      (LABEL_TAC "fx") MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let fx = find (fun v -> name_of v = "fx") (frees(concl(assoc "fx" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_absorb_short_events" [num entry;fx])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ctx:int32`;`src:int32`;`S:1600 word`;`pos:num`;
                         `len:num`;`M:num`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 32 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;
      NONOVERLAPPING_CLAUSES; WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
    SUBGOAL_THEN `M < 2 EXP (8*len)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl th) = `M:num`)) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BOUND];ALL_TAC] THEN
    SUBGOAL_THEN `pos+len<=200` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN (bound `val(word len:int32) < val(word_sub (word rate) (word pos):int32)`) ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `pos+len<=200 ==> pos<4294967296 /\ len<4294967296`] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--15) THEN RV32_IMAGE_STEPS_TAC exec (16--20) THEN
    RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_xor_bytes):int32` 21 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "fx"
     [`read events s`;`ctx:int32`;`src:int32`;`pos:num`;`len:num`;`S:1600 word`;`M:num`;
      `pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] 22 THEN
    RV32_IMAGE_STEPS_TAC exec (23--33) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[MLDSA_RV32_ABSORB_SHORT; FST;SND;GSYM WORD_ADD;ADD_SYM] THEN
    REWRITE_TAC[mldsa_rv32_absorb_short_events;LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      WORD_RULE `word_sub (word_add sp (word 32)) (word 32):int32 = sp`] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[MAP;APPEND;GSYM APPEND_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SHAKE128_ABSORB_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_absorb_short "mldsa_shake128_absorb" (layout "mldsa_shake128_absorb") 168);;

let MLDSA_SHAKE256_ABSORB_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_absorb_short "mldsa_shake256_absorb" (layout "mldsa_shake256_absorb") 136);;
