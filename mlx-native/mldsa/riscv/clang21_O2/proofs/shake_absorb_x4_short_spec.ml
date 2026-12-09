(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_x4_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_absorb_x4_model_spec.ml";;

let mldsa_rv32_x4_absorb_short_events = new_definition
 `mldsa_rv32_x4_absorb_short_events fx (a:int32) d rate len pc stackpointer ra =
   let sp = word_sub stackpointer (word 48) in
   let pad = \i:num. word_add sp (word 15) in
   let ip = \n. word(pc+n):int32 in
   let save = MAP (\n. EventStore(word_add sp (word n),4)) [16;20;24;28;32;36;40;44] in
   let first = APPEND (fx a d 0 len pc (ip 0x4b64))
      (APPEND [EventJump(ip 0x4b60,ip mldsa_keccakf1600x4_xor_bytes,T);EventJump(ip 0x4b3c,ip 0x4b40,F);
               EventJump(ip 0x4af0,ip 0x4b3c,T);EventStore(pad 0,1)] save) in
   let domain = APPEND (fx a pad len 1 pc (ip 0x4b98))
     (APPEND [EventJump(ip 0x4b94,ip mldsa_keccakf1600x4_xor_bytes,T);EventJump(ip 0x4b68,ip 0x4b74,T)] first) in
   let last_byte = APPEND (fx a pad (rate-1) 1 pc (ip 0x4bc8))
     (APPEND [EventJump(ip 0x4bc4,ip mldsa_keccakf1600x4_xor_bytes,T);EventStore(pad 0,1)] domain) in
   CONS (EventJump(ip 0x4bec,ra,T))
     (APPEND (MAP (\n. EventLoad(word_add sp (word n),4)) [16;20;24;28;32;36;40;44]) last_byte)`;;

(* ML-DSA matrix and eta sampling absorb 34 and 66 bytes respectively.
   The domain byte and the final pad byte occupy separate offsets. *)
let MLDSA_KECCAK_ABSORB_ONCE_X4_SHORT_IMAGE_FULL  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mld_keccak_absorb_once_x4"
    (layout_range "mld_keccak_absorb_once_x4") in
  let whole = MLDSA_NATIVE_KECCAKF1600X4_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
  let num = mk_small_numeral in
  let local i = mk_var("p" ^ string_of_int i,`:int32`) in
  let ptr i = mk_comb(`d:num->int32`,num i) in
  let pad = `\i:num. word_add sp (word 15):int32` in
  let stack = WORD_RULE `word_sub (word_add sp (word 48)) (word 48):int32 = sp` in
  let jump = RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600x4_xor_bytes):int32` in
  let call n d off len states data =
    MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;EXP;WORD_XOR_0;WORD_ADD_0;VAL_WORD_0]
      exec "fx" [`read events s`;`a:int32`;d;off;len;states;data;`pc:num`;`cp:num`;`ms:num`;`rb:num`;`read RA s`] n in
  let byte n v =
    SUBGOAL_THEN (vsubst[mk_var("s" ^ string_of_int n,`:riscvstate`),`s:riscvstate`;num v,`v:num`]
     `read(memory :> bytes(word_add sp (word 15),1)) s = v`) ASSUME_TAC THENL
     [REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BYTES8] THEN
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN CONV_TAC WORD_REDUCE_CONV;ALL_TAC] in
  prove
   (`?trace. !e a d rate len M pc cp ms rb stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 stackpointer /\ aligned 4 ra /\
     0<len /\ len+1<rate /\ rate<=200 /\
     nonoverlapping (a,800) (word_sub stackpointer (word 48),48) /\
     ALLPAIRS nonoverlapping [a,800;word_sub stackpointer (word 48),48]
       [word pc,libmldsa_size;d 0,len;d 1,len;d 2,len;d 3,len]
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc + mld_keccak_absorb_once_x4) /\ read RA s = ra /\ read SP s = stackpointer /\
           C_ARGUMENTS [a;word rate;d 0;d 1;d 2;d 3;word len] s /\
           (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s = (word 0:1600 word)) /\
           (!i. i<4 ==> read(memory :> bytes(d i,len)) s = (M:num->num) i) /\ read events s = e)
      (\s. read PC s = ra /\
           (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s =
                        mld_keccak_absorb_once rate 31 len (M i)) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace a d rate len pc stackpointer ra /\
                memaccess_inbounds e2 [a,800;d 0,len;d 1,len;d 2,len;d 3,len;word_sub stackpointer (word 48),48]
                                     [a,800;word_sub stackpointer (word 48),48]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(a,800);memory :> bytes(word_sub stackpointer (word 48),48)])`,
    X_CHOOSE_THEN (mk_var("fx",type_of(fst(dest_exists(concl whole)))))
      (LABEL_TAC "fx" o CONV_RULE(DEPTH_CONV EXPAND_CASES_CONV)) whole THEN
    W(fun (asl,_) -> let f = find(fun v -> name_of v="fx")(frees(concl(assoc "fx" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_x4_absorb_short_events" [f])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`d:num->int32`;`rate:num`;`len:num`;
                         `M:num->num`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 48 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN MAP_EVERY (fun i -> ABBREV_TAC(mk_eq(local i,ptr i))) (0--3) THEN
    REWRITE_TAC[stack;C_ARGUMENTS;KECCAK_READ_STATE;VAL_WORD_0;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV NUM_MULT_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    MLDSA_SPONGE_INIT_TAC [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] THEN
    MAP_EVERY (fun i -> let m = mk_comb(`M:num->num`,num i) in
      SUBGOAL_THEN (vsubst[m,`m:num`] `m<2 EXP (8*len)`) ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check(fun th -> is_eq(concl th) && rhs(concl th)=m)) THEN
        REWRITE_TAC[READ_COMPONENT_COMPOSE;READ_BYTES_BOUND];ALL_TAC]) (0--3) THEN
    SUBGOAL_THEN `1<=rate /\ len+1<=200 /\ rate-1+1<=200 /\ 0+len<=200 /\
       val(word len:int32)<val(word rate:int32) /\ ~(word len:int32=word 0) /\
       ~(word len:int32=word(rate-1))` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[MOD_LT;ARITH_RULE `len+1<rate /\ rate<=200 ==> len<4294967296 /\ rate<4294967296 /\ rate-1<4294967296`] THEN
      ASM_ARITH_TAC;ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--20) THEN RV32_IMAGE_STEPS_TAC exec (21--28) THEN jump 29 THEN
    call 30 `d:num->int32` `0` `len:num` `\i:num. word 0:1600 word` `M:num->num` THEN
    SUBGOAL_THEN `word_sub (word rate) (word 1):int32 = word(rate-1)`
      (fun th -> ASSUME_TAC th THEN ASSUME_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
        (REWRITE_RULE[WORD_RULE `word_sub x y:int32 = word_add x (word_neg y)`] th))) THENL
     [GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (31--40) THEN jump 41 THEN
    byte 41 31 THEN call 42 pad `len:num` `1` `\i. word((M:num->num) i):1600 word` `\i:num. 31` THEN
    RV32_IMAGE_STEPS_TAC exec (43--53) THEN jump 54 THEN byte 54 128 THEN
    call 55 pad `rate-1` `1` `\i. word_xor (word((M:num->num) i):1600 word) (word(2 EXP (8*len)*31))` `\i:num. 128` THEN
    RV32_IMAGE_STEPS_TAC exec (56--65) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[GSYM MLDSA_X4_SHORT_PADDED_MESSAGE] THEN
    REWRITE_TAC[mld_keccak_finalize;mldsa_rv32_x4_absorb_short_events;stack;LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;MAP;APPEND;GSYM APPEND_ASSOC] THEN
    ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
