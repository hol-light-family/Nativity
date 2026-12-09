(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_fips202.ml";;

let mldsa_rv32_finalize_events = new_definition
 `mldsa_rv32_finalize_events entry rate fx (ctx:int32) pos pc stackpointer ra =
    let sp = word_sub stackpointer (word 16) in
    let ip = \n. word(pc+(entry+n)):int32 in
    let xor_pc = word(pc + mldsa_keccakf1600_xor_bytes):int32 in
    let first = fx ctx (word_add sp (word 7)) pos 1 pc (ip 56) in
    let last_byte = fx ctx (word_add sp (word 6)) (rate-1) 1 pc (ip 80) in
    APPEND [EventJump(ip 100,ra,T); EventLoad(word_add sp (word 8),4);
            EventLoad(word_add sp (word 12),4); EventStore(word_add ctx (word 200),4)]
     (APPEND last_byte (CONS (EventJump(ip 76,xor_pc,T)) (APPEND first
       [EventJump(ip 52,xor_pc,T); EventStore(word_add sp (word 6),1);
        EventStore(word_add sp (word 7),1); EventLoad(word_add ctx (word 200),4);
        EventStore(word_add sp (word 8),4); EventStore(word_add sp (word 12),4)])))`;;

let mldsa_rv32_finalize name entry rate =
  let num = mk_small_numeral in
  let stmt = vsubst [num entry,`entry:num`;num rate,`rate:num`]
   `?trace. !e ctx (S:1600 word) pos pc cp ms rb stackpointer ra.
       aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
       aligned 16 stackpointer /\ aligned 4 ctx /\ aligned 4 ra /\ pos<=rate /\
       nonoverlapping (ctx,204) (word_sub stackpointer (word 16),16) /\
       ALLPAIRS nonoverlapping [ctx,204;word_sub stackpointer (word 16),16] [word pc,libmldsa_size]
       ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
             read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
             C_ARGUMENTS [ctx] s /\ read(memory :> wbytes ctx) s = S /\
             read(memory :> bytes32(word_add ctx (word 200))) s = word pos /\ read events s = e)
        (\s. read PC s = ra /\ read(memory :> wbytes ctx) s = mld_keccak_finalize rate 31 S pos /\
             read(memory :> bytes32(word_add ctx (word 200))) s = word rate /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace ctx pos pc stackpointer ra /\
                   memaccess_inbounds e2 [ctx,204;word_sub stackpointer (word 16),16]
                                         [ctx,204;word_sub stackpointer (word 16),16]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(ctx,204);memory :> bytes(word_sub stackpointer (word 16),16)])` in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+104) in
  let call n off src byte state =
    let st = mk_var("s" ^ string_of_int(n-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    SUBGOAL_THEN (vsubst [src,`src:int32`;st,`s:riscvstate`;num byte,`b:num`]
      `read(memory :> bytes(src,1)) s = b`)
      ASSUME_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BYTES8] THEN
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] THEN
    MLDSA_SIGNING_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "fx"
      [`read events s`;`ctx:int32`;src;off;`1`;state;num byte;`pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] n in
  let jump = RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_xor_bytes):int32` in
  prove(stmt,
    X_CHOOSE_THEN (mk_var("fx",type_of(fst(dest_exists(concl MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL)))))
      (LABEL_TAC "fx") MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let fx = find (fun v -> name_of v = "fx") (frees(concl(assoc "fx" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_finalize_events" [num entry;num rate;fx])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`ctx:int32`;`S:1600 word`;`pos:num`;
                         `pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;
      NONOVERLAPPING_CLAUSES; WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC [`S0`] THEN
    SUBGOAL_THEN `pos+1<=200` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--13) THEN jump 14 THEN
    call 15 `pos:num` `word_add sp (word 7):int32` 31 `S:1600 word` THEN
    RV32_IMAGE_STEPS_TAC exec (16--20) THEN jump 21 THEN
    call 22 (num(rate-1)) `word_add sp (word 6):int32` 128 `word_xor (S:1600 word) (word(2 EXP (8*pos)*31))` THEN
    RV32_IMAGE_STEPS_TAC exec (23--28) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[mld_keccak_finalize; mldsa_rv32_finalize_events; LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      WORD_RULE `word_sub (word_add sp (word 16)) (word 16):int32 = sp`] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_NATIVE_SHAKE128_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_finalize "mldsa_shake128_finalize" (layout "mldsa_shake128_finalize") 168);;

let MLDSA_NATIVE_SHAKE256_FINALIZE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_finalize "mldsa_shake256_finalize" (layout "mldsa_shake256_finalize") 136);;
