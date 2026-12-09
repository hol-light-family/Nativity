(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_x4_short_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let MLDSA_X4_ZERO_STATES_STMT =
 `!s:riscvstate a. (!j. j<800 ==> read(memory :> bytes8(word_add a (word j))) s = word 0)
        ==> !i. i<4 ==> read(memory :> bytes(word_add a (word(200*i)),200)) s = 0`;;

let MLDSA_X4_ZERO_STATES = assume_spec MLDSA_X4_ZERO_STATES_STMT;;

let mldsa_rv32_x4_absorb_once_events = new_definition
 `mldsa_rv32_x4_absorb_once_events entry rate fill absorb (a:int32) d len pc stackpointer ra =
   let sp = word_sub stackpointer (word 32) in
   let ip = \n. word(pc+(entry+n)):int32 in
   let save = MAP (\n. EventStore(word_add sp (word n),4)) [4;8;12;16;20;24;28] in
   let cleared = APPEND (fill pc a (word 0:int32) (word 800:int32) (ip 72))
      (CONS (EventJump(ip 68,word(pc + plt_memset),T)) save) in
   APPEND (absorb a d rate len pc stackpointer ra)
    (CONS (EventJump(ip 136,word(pc + mld_keccak_absorb_once_x4),T))
      (APPEND (MAP (\n. EventLoad(word_add sp (word n),4)) [4;8;12;16;20;24;28]) cleared))`;;

let mldsa_rv32_x4_absorb_once_short name entry rate =
  let num = mk_small_numeral in
  let bind = vsubst[num entry,`entry:num`;num rate,`rate:num`] in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+140) in
  let witness label th = X_CHOOSE_THEN (mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let stack = [WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32 = sp`;
               WORD_RULE `word_sub (word_add sp (word 48)) (word 32):int32 = word_add sp (word 16)`] in
  let ptr i = mk_comb(`d:num->int32`,num i) in
  let local i = mk_var("p" ^ string_of_int i,`:int32`) in
  let imports = [`cp:num`;`val(mf:int32)`;`rb:num`] in
  prove
   (bind `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?trace. !e a d len M pc cp rb stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 mf /\ aligned 4 ra /\
     0<len /\ len+1<rate /\ nonoverlapping (a,800) (word_sub stackpointer (word 48),48) /\
     ALLPAIRS nonoverlapping [a,800;word_sub stackpointer (word 48),48]
       [word pc,libmldsa_size;ea,el;d 0,len;d 1,len;d 2,len;d 3,len]
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp (val mf) rb) /\
           read PC s = word(pc+entry) /\ read RA s = ra /\ read SP s = stackpointer /\
           C_ARGUMENTS [a;d 0;d 1;d 2;d 3;word len] s /\
           (!i. i<4 ==> read(memory :> bytes(d i,len)) s = (M:num->num) i) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\
           (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s =
                        mld_keccak_absorb_once rate 31 len (M i)) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace a d len pc stackpointer ra /\
                memaccess_inbounds e2 [a,800;d 0,len;d 1,len;d 2,len;d 3,len;word_sub stackpointer (word 48),48;
                                       word(pc + got_memset),4;ea,el]
                                     [a,800;word_sub stackpointer (word 48),48]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(a,800);memory :> bytes(word_sub stackpointer (word 48),48)])`,
    REPEAT GEN_TAC THEN DISCH_THEN(witness "fill" o MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL)) THEN
    witness "absorb" (CONV_RULE(DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_MULT_CONV)
                     MLDSA_KECCAK_ABSORB_ONCE_X4_SHORT_IMAGE_FULL) THEN
    W(fun (asl,_) -> let get n = find(fun v -> name_of v=n)(frees(concl(assoc n asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_x4_absorb_once_events" [num entry;num rate;get "fill";get "absorb"])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`d:num->int32`;`len:num`;`M:num->num`;`pc:num`;`cp:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN MAP_EVERY(fun i -> ABBREV_TAC(mk_eq(local i,ptr i))) (0--3) THEN
    REWRITE_TAC(stack @ [C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned 16 (word_add sp (word 16):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--17) THEN RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` 18 THEN
    MLDSA_SIGNING_CALL_TAC exec "fill" [`read events s`;`pc:num`;`a:int32`;`word 0:int32`;`word 800:int32`;`read RA s`] 19 THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[WORD_ADD_0] o CONV_RULE(DEPTH_CONV NUM_MULT_CONV) o
       CONV_RULE(DEPTH_CONV EXPAND_CASES_CONV) o MATCH_MP MLDSA_X4_ZERO_STATES) THEN
    RV32_IMAGE_STEPS_TAC exec (20--35) THEN RV32_JALR_STEP_TAC exec `word(pc + mld_keccak_absorb_once_x4):int32` 36 THEN
    MLDSA_SPONGE_CALL_TAC ~simps:(stack @ [KECCAK_READ_STATE;VAL_WORD_0;WORD_ADD_0]) exec "absorb"
     ([`read events s`;`a:int32`;`d:num->int32`;num rate;`len:num`;`M:num->num`;`pc:num`] @ imports @ [`read SP s`;`ra:int32`]) 37 THEN
    RULE_ASSUM_TAC(REWRITE_RULE stack) THEN ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC(stack @ [mldsa_rv32_x4_absorb_once_events;LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;MAP;APPEND;GSYM APPEND_ASSOC;
      GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLDSA_SHAKE128X4_ABSORB_ONCE_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_absorb_once_short "mldsa_shake128x4_absorb_once"
    (layout "mldsa_shake128x4_absorb_once") 168);;

let MLDSA_SHAKE256X4_ABSORB_ONCE_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_absorb_once_short "mldsa_shake256x4_absorb_once"
    (layout "mldsa_shake256x4_absorb_once") 136);;
