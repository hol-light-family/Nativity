(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_squeezeblocks_x4_loop_spec.ml";;

let MLDSA_X4_SQUEEZE_BLOCK_BYTE =
  REWRITE_RULE[GSYM mldsa_rv32_squeeze_blocks] MLD_SQUEEZE_BLOCKS_BYTE;;

let mldsa_rv32_x4_squeeze_events = new_definition
 `mldsa_rv32_x4_squeeze_events loop entry (a:int32) (d:num->int32) n pc (stackpointer:int32) (ra:int32) =
   let ip = \k. word(pc+(entry+k)):int32 in let sp = word_sub stackpointer (word 32) in
   CONS (EventJump(ip 164,ra,T))
    (if n=0 then [EventJump(ip 0,ip 164,T)] else
     APPEND (MAP (\k. EventLoad(word_add sp (word k),4)) [4;8;12;16;20;24;28])
      (APPEND (loop a d n pc sp)
       (APPEND (MAP (\k. EventStore(word_add sp (word k),4)) [4;8;12;16;20;24;28])
               [EventJump(ip 0,ip 4,F)])))`;;

let mldsa_rv32_x4_squeezeblocks name entry rate loop =
  let num = mk_small_numeral in
  let bind = vsubst[num entry,`entry:num`;num rate,`r:num`] in
  let exec = MLDSA_SIGNING_EXEC name (entry,entry+168) in
  let scalarize = DEPTH_CONV EXPAND_CASES_CONV THENC DEPTH_CONV NUM_MULT_CONV in
  let stack = [WORD_RULE `word_sub (word_add sp (word 336)) (word 336):int32 = sp`;
               WORD_RULE `word_sub (word_add sp (word 336)) (word 32):int32 = word_add sp (word 304)`;
               WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32 = sp`] in
  let ptr i = mk_comb(`d:num->int32`,num i) and local i = mk_var("p" ^ string_of_int i,`:int32`) in
  prove
   (bind `?trace. !e a d n S pc cp ms rb stackpointer ra.
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 a /\ aligned 16 stackpointer /\ aligned 4 ra /\
     n<2 EXP 32 /\ PAIRWISE nonoverlapping
     [a,800;word_sub stackpointer (word 336),336;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n;word pc,libmldsa_size]
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
           read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = ra /\
           C_ARGUMENTS [d 0;d 1;d 2;d 3;word n;a] s /\
           (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = (S:num->1600 word) j) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<4 ==> read(memory :> wbytes(word_add a (word(200*j)))) s = keccak_squeeze n (S j)) /\
           (!j. j<4 ==> read(memory :> bytes(d j,r*n)) s = mldsa_rv32_squeeze_blocks r (S j) n) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace a d n pc stackpointer ra /\
                memaccess_inbounds e2 [a,800;word_sub stackpointer (word 336),336;word(pc + rodata_mld_KeccakF_RoundConstants),192;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]
                                      [a,800;word_sub stackpointer (word 336),336;d 0,r*n;d 1,r*n;d 2,r*n;d 3,r*n]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bytes(a,800);memory :> bytes(word_sub stackpointer (word 336),336);
                  memory :> bytes(d 0,r*n);memory :> bytes(d 1,r*n);memory :> bytes(d 2,r*n);memory :> bytes(d 3,r*n)])`,
    X_CHOOSE_THEN (mk_var("loop",type_of(fst(dest_exists(concl loop)))))
      (LABEL_TAC "loop" o CONV_RULE scalarize) loop THEN
    W(fun (asl,_) -> let f = find(fun v -> name_of v="loop")(frees(concl(assoc "loop" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_x4_squeeze_events" [f;num entry])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`d:num->int32`;`n:num`;`S:num->1600 word`;
                         `pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN WORD_FORALL_OFFSET_TAC 336 THEN
    MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN CONV_TAC scalarize THEN
    MAP_EVERY(fun i -> ABBREV_TAC(mk_eq(local i,ptr i))) (0--3) THEN
    REWRITE_TAC(stack @ [C_ARGUMENTS;WORD_ADD_0;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALL;NONOVERLAPPING_CLAUSES]) THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
    SUBGOAL_THEN `word n:int32=word 0 <=> n=0` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ;VAL_WORD_0;VAL_WORD;DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT];ALL_TAC] THEN
    ASM_CASES_TAC `n=0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN RV32_IMAGE_STEPS_TAC exec [1;2] THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC(stack @ [mldsa_rv32_x4_squeeze_events;LET_DEF;LET_END_DEF;keccak_squeeze;MULT_CLAUSES;ADD_CLAUSES;
        mldsa_rv32_squeeze_blocks;NSUM_CLAUSES_NUMSEG_LT;READ_COMPONENT_COMPOSE;READ_BYTES_TRIVIAL;
        MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;memaccess_inbounds_def;ALL;APPEND]) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
      SUBGOAL_THEN `0<n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      SUBGOAL_THEN `aligned 16 (word_add sp (word 304):int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
      RV32_IMAGE_STEPS_TAC exec (1--15) THEN
      MLDSA_SPONGE_CALL_TAC ~simps:(stack @ [KECCAK_READ_STATE;WORD_ADD_0]) exec "loop"
       [`read events s`;`a:int32`;`d:num->int32`;`n:num`;`S:num->1600 word`;`pc:num`;`cp:num`;`ms:num`;`rb:num`;
        `word_add sp (word 304):int32`] 16 THEN
      RV32_IMAGE_STEPS_TAC exec (17--25) THEN ENSURES_FINAL_STATE_TAC THEN
      REWRITE_TAC(stack @ [mldsa_rv32_x4_squeeze_events;LET_DEF;LET_END_DEF;MAP;APPEND;GSYM APPEND_ASSOC;
        GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;ADD_CLAUSES;MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`]) THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SHAKE128X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_squeezeblocks "mldsa_shake128x4_squeezeblocks"
    (layout "mldsa_shake128x4_squeezeblocks") 168 MLDSA_SHAKE128X4_SQUEEZE_LOOP);;

let MLDSA_NATIVE_SHAKE256X4_SQUEEZEBLOCKS_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_rv32_x4_squeezeblocks "mldsa_shake256x4_squeezeblocks"
    (layout "mldsa_shake256x4_squeezeblocks") 136 MLDSA_SHAKE256X4_SQUEEZE_LOOP);;
