(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;

let RV32_NOISE_NONCE_STMT =
 `!s:riscvstate a sd (v:int32). LENGTH sd = 32 /\
    read(memory :> bytes(a,32)) s = num_of_bytelist sd /\
    read(memory :> bytes8(word_add a (word 32))) s = word_zx v
    ==> read(memory :> bytes(a,33)) s = num_of_bytelist(APPEND sd [word_zx v])`;;

let RV32_NOISE_NONCE = assume_spec RV32_NOISE_NONCE_STMT;;

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let RV32_NOISE_TAGS_RULE ?(functional=false) ?(safe=false) symbol mixed size =
  let n = mk_small_numeral and entry = layout symbol in
  let at = vsubst[n(entry+0x1c4),`first:num`;n(entry + (if mixed then 0x264 else 0x25c)),`next:num`;
    n(layout "mlkem_shake256x4"),`shake:num`;n size,`size:num`] in
  let ptr j = vsubst[n j,`off:num`] `word_add sp (word off):int32` in
  let streams = map (fun j -> ptr(288+size*j)) (0--3)
  and slots = map (fun j -> ptr(32+64*j)) (0--3) in
  let live = (if mixed then [`S1`,hd streams;`S8`,hd slots] else []) @
    zip (if mixed then [`S5`;`S6`;`S7`] else [`S6`;`S7`;`S5`]) (tl streams) in
  let fact = mk_abs(`s:riscvstate`,list_mk_conj(map (fun (r,p) ->
    vsubst[r,`reg:(riscvstate,int32)component`;p,`p:int32`] `read reg (s:riscvstate) = p:int32`) live)) in
  let args = mk_list(streams@[mk_comb(`word:num->int32`,n size)]@fst(chop_list 3 slots),`:int32`) in
  let pre,post = `s:riscvstate`, `e:(32 address_uarch_event)list` in
  let tagged = mk_abs(pre,list_mk_conj(map2 (fun j a -> vsubst[a,`a:int32`;n j,`j:num`]
    `read(memory :> bytes(a,33)) s = num_of_bytelist(APPEND sd [word_zx((nonce:num->int32) j)])`) (0--3) slots)) in
  let stmt = at
    `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
     ?f. !e sp seed (sd:byte list) (nonce:num->int32) pc mf mr.
       aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 32 sp /\ aligned 4 mc /\
       LENGTH sd = 32 /\ ALL (nonoverlapping (sp,260)) [word pc,libmlkem_size; ea,el; seed,32]
       ==> ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
             read PC s = word(pc+first) /\ read SP s = sp /\ read S8 s = seed /\
             read S7 s = nonce 0 /\ read S6 s = nonce 1 /\ read S5 s = nonce 2 /\ read S1 s = nonce 3 /\
             read(memory :> bytes(seed,32)) s = num_of_bytelist sd /\
             read(memory :> bytes(word_add sp (word 32),32)) s = num_of_bytelist sd /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = word(pc+shake) /\ read RA s = word(pc+next) /\
             C_ARGUMENTS ARGS s /\ read(memory :> bytes32 sp) s = word_add sp (word 224) /\
             read(memory :> bytes32(word_add sp (word 4))) s = word 33 /\ LIVE s /\ TAGGED s /\
             (?es. read events s = APPEND es e /\ es = f sp seed pc /\
                   memaccess_inbounds es [seed,32; sp,260; ea,el;word(pc+got_memcpy),4] [sp,260]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S5;S6;S7;S8;S9;S10;S11] ,,
         MAYCHANGE [memory :> bytes(sp,8); memory :> bytes(word_add sp (word 64),193)])` in
  let outer,b = strip_forall stmt in let lib,b = dest_imp b in
  let f,b = dest_exists b in let inner,b = strip_forall b in
  let stmt = list_mk_forall(outer,mk_imp(lib,mk_exists(f,list_mk_forall(inner,
    vsubst[args,`ARGS:int32 list`;fact,`LIVE:riscvstate->bool`;tagged,`TAGGED:riscvstate->bool`] b)))) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let copy = [`read events s`;`pc:num`;`read A0 s`;`seed:int32`;
              `word 32:int32`;`num_of_bytelist sd`;`read RA s`] in
  let call j =
    let jump = 6+7*j in
    RV32_IMAGE_STEPS_TAC exec ((jump-5)--(jump-1)) THEN
    RV32_JALR_STEP_TAC exec `word(pc+plt_memcpy):int32` jump THEN
    RV32_RANDOM_CALL_TAC exec "copy" (if functional then tl copy else if safe then filter ((<>) `num_of_bytelist sd`) copy else copy) (jump+1) in
  let jump = if mixed then 43 else 41 in
  let target = if safe then dec_safe_stmt stmt [] (filter (fun c -> not(free_in `num_of_bytelist` c)))
               else rv32_keypair_block_stmt functional stmt in
  prove(target, REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
    let spec = if functional then MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT else if safe then MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE else MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL in
    RV32_KEYPAIR_BIND_BLOCK "copy" (MATCH_MP(SPEC_ALL spec) lib)) THEN
    RV32_KEYPAIR_BLOCK_WITNESS_TAC functional THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN SUBGOAL_THEN `aligned 16 (sp:int32)` ASSUME_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
                       MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    MAP_EVERY call (0--2) THEN RV32_IMAGE_STEPS_TAC exec (22--(jump-1)) THEN
    RV32_JALR_STEP_TAC exec (at `word(pc+shake):int32`) jump THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [MATCH_MP_TAC RV32_NOISE_NONCE THEN ASM_REWRITE_TAC[] THEN
           REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) -> let _,b = dest_exists w in
             EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,post] (lhs(hd(conjuncts b))))) THEN
           REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; APPEND_NIL] THEN
           CONJ_TAC THENL [UNIFY_REFL_TAC; DISCHARGE_MEMACCESS_INBOUNDS_TAC];
           MONOTONE_MAYCHANGE_TAC]);;

let MLKEM512_NOISE4_TAGS = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE "mlkem512_poly_getnoise_eta1_4x" false 192);;
let MLKEM768_NOISE4_TAGS = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE "mlkem768_poly_getnoise_eta1_4x" false 128);;
let MLKEM1024_NOISE4_TAGS = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE "mlkem1024_poly_getnoise_eta1_4x" false 128);;
let MLKEM512_NOISE1122_TAGS = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE "mlkem512_poly_getnoise_eta1122_4x" true 192);;
