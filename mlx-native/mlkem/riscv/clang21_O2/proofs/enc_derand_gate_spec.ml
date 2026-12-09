(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_compare_spec.ml";;
needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "lib/riscv/calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k4_spec.ml";;

(* Start after the prologue has saved the API arguments and aligned SP.
   The two work buffers and the vector wrappers' spill area are disjoint.
   The saved return address and callee-saved registers lie above them. *)

let enc_gate_inst k loop reject =
  let variant = "mlkem" ^ string_of_int (256*k) in
  let guard = loop + (if k = 4 then 108 else 104) in
  vsubst (map (fun (n,v) -> mk_small_numeral n,v)
   [384*k,`packed:num`; 512*k,`size:num`; 256*k,`nc:num`; 384*k+32,`vbase:num`;
    loop-64,`entry:num`; loop,`loop:num`; loop+28,`back:num`; loop+32,`tail:num`;
    guard,`guard:num`; guard+4,`pass:num`; reject,`reject:num`;
    loop-52,`dcall:num`; loop-48,`dret:num`;
    loop-40,`rcall:num`; loop-36,`rret:num`;
    loop-20,`ecall:num`; loop-16,`eret:num`;
    loop+76,`wipe1:num`; loop+80,`wret1:num`; guard-4,`wipe2:num`;
    layout(variant ^ "_polyvec_frombytes"),`frombytes:num`;
    layout(variant ^ "_polyvec_reduce"),`reduce:num`;
    layout(variant ^ "_polyvec_tobytes"),`tobytes:num`]);;

let enc_gate_stmt inst = inst
 `!mf ea el ev. memset_safety_contract mf ea el ev ==>
   ?f. !e pk n sp pc mc mr.
     aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
     aligned 16 sp /\ aligned 4 mf /\
     PAIRWISE nonoverlapping
       [pk,packed; word_add sp (word 32),packed; word_add sp (word vbase),size;
        word_sub sp (word 16),16] /\
     ALLPAIRS nonoverlapping
       [pk,packed; word_add sp (word 32),packed; word_add sp (word vbase),size;
        word_sub sp (word 16),16] [word pc,libmlkem_size] /\
     ALLPAIRS nonoverlapping
       [word_add sp (word 32),packed; word_add sp (word vbase),size;
        word_sub sp (word 16),16] [ea,el]
     ==> ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
               read PC s = word(pc+entry) /\ read SP s = sp /\
               read S2 s = pk /\ read A2 s = pk /\
               read (memory :> bytes(pk,packed)) s = n /\
               read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. let valid = !i. i < nc ==> (n DIV 2 EXP (12*i)) MOD 2 EXP 12 < 3329 in
               read PC s = word(if valid then pc+pass else pc+reject) /\
               read S7 s = word_add sp (word vbase) /\
               (?e2. read events s = APPEND e2 e /\ e2 = f pk sp pc valid /\
                     memaccess_inbounds e2
                       [pk,packed; word_add sp (word 32),packed; word_add sp (word vbase),size;
                        word_sub sp (word 16),16; word(pc+got_memset),4; ea,el]
                       [word_add sp (word 32),packed; word_add sp (word vbase),size;
                        word_sub sp (word 16),16]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S5; S6; S7] ,,
           MAYCHANGE [memory :> bytes(word_add sp (word 32),packed);
                      memory :> bytes(word_add sp (word vbase),size);
                      memory :> bytes(word_sub sp (word 16),16)])`;;

let enc_gate_trace inst = inst
 `\(pk:int32) (sp:int32) pc valid.
    let v = word_add sp (word vbase) and b = word_add sp (word 32)
    and tmp = word_sub sp (word 16) in
    ITLIST APPEND
     [[EventJump(word(pc+guard),word(if valid then pc+pass else pc+reject),~valid)];
      wipe pc v (word 0:int32) (word size:int32) (word(pc+guard):int32);
      [EventJump(word(pc+wipe2),word(pc+plt_memset),T)];
      wipe pc b (word 0) (word packed) (word(pc+wret1));
      [EventJump(word(pc+wipe1),word(pc+plt_memset),T)];
      ENUMERATEL packed (checkpk_compare_events pk b (pc+loop) (pc+back) (pc+tail) packed);
      enc v b pc tmp (word(pc+eret):int32);
      [EventJump(word(pc+ecall),word(pc+tobytes),T)];
      red v pc tmp (word(pc+rret):int32);
      [EventJump(word(pc+rcall),word(pc+reduce),T)];
      dec pk v pc tmp (word(pc+dret):int32);
      [EventJump(word(pc+dcall),word(pc+frombytes),T)]] []`;;

let ENC_GATE_CHOOSE name th =
  X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th;;

let ENC_GATE_BIND name th =
  if is_exists(concl th) then ENC_GATE_CHOOSE name th else LABEL_TAC name th;;

let enc_gate_args state args th =
  let ev=mk_comb(`read events`,state) in
  SPECL((if type_of(fst(dest_forall(concl th)))=type_of ev then [ev] else [])@args) th;;

let ENC_GATE_RULE ?(functional=false) k loop reject exec compare dec red enc =
  let inst = enc_gate_inst k loop reject in
  let l = inst `list_of_seq (\i. word(((n DIV 2 EXP (12*i)) MOD 2 EXP 12) MOD 3329):int16) nc` in
  let m = vsubst [l,`l:int16 list`] `num_of_wordlist(MAP (word_zx:int16->12 word) l)` in
  let s i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let call label i inputs =
    let at = vsubst [s i,`s:riscvstate`] in
    let callee_args = if label = "wipe" then
      [`pc:num`; `read A0 s`; `read A1 s`; `read A2 s`; `read RA s`]
      else inputs @ [`pc:num`; `mc:num`; `val(mf:int32)`; `mr:num`; `read SP s`; `read RA s`] in
    let lengths = map (WORD_REDUCE_CONV o inst) [`val(word packed:int32)`;`val(word size:int32)`] in
    (if label = "wipe" then ALL_TAC else
       RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (s i)) THEN
    USE_THEN label (MP_TAC o enc_gate_args (s i) (map at callee_args)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC(lengths @ [ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;WORD_ADD]) THEN
      REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC (lengths @ [C_ARGUMENTS; C_RETURN; MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int (i+1)) in
  let wipe2 = if k = 4 then 34 else 33 in
  let stmt=enc_gate_stmt inst in
  prove((if functional then dec_correct_stmt stmt else stmt),
    MAP_EVERY X_GEN_TAC [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] THEN
    DISCH_THEN (ENC_GATE_BIND "wipe" o MATCH_MP (SPECL
      [`mf:int32`;`ea:int32`;`el:num`;`ev:num`] (if functional then MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
       else MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE))) THEN
    ENC_GATE_CHOOSE "dec" dec THEN ENC_GATE_CHOOSE "red" red THEN ENC_GATE_CHOOSE "enc" enc THEN
    (if functional then ALL_TAC else EXISTS_TAC (enc_gate_trace inst)) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; ALL; PAIRWISE; ALLPAIRS; NONOVERLAPPING_CLAUSES;
                MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`; `pc:num`; `mc:num`; `val(mf:int32)`; `mr:num`]
       MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS; EQT_ELIM(DIVIDES_CONV `4 divides 4096`)]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN (inst `n < 2 EXP (12*nc)`) ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE(inst `12*nc = 8*packed`)] THEN
      UNDISCH_THEN (inst `read(memory :> bytes(pk,packed)) s0 = n`) (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (1--3) THEN RV32_JALR_STEP_TAC exec (inst `word(pc+frombytes):int32`) 4 THEN
    call "dec" 4 [`read A0 s`;`read A1 s`;`n:num`] THEN
    RV32_IMAGE_STEPS_TAC exec (6--7) THEN RV32_JALR_STEP_TAC exec (inst `word(pc+reduce):int32`) 8 THEN
    call "red" 8 [`read A0 s`;`\i. word((n DIV 2 EXP (12*i)) MOD 2 EXP 12):int16`] THEN
    SUBGOAL_THEN (inst(vsubst [l,`l:int16 list`]
      `read (memory :> bytes(word_add sp (word vbase),size)) s9 = num_of_wordlist (l:int16 list)`)) ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE(inst `size = 2*nc`)] THEN MATCH_MP_TAC CHECKPK_BYTES16_LIST THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC CHECKPK_REDUCED THEN
      REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (10--13) THEN RV32_JALR_STEP_TAC exec (inst `word(pc+tobytes):int32`) 14 THEN
    call "enc" 14 [`read A0 s`;`read A1 s`;l] THEN RULE_ASSUM_TAC(REWRITE_RULE[CHECKPK_LIST_PROPS]) THEN
    RV32_IMAGE_STEPS_TAC exec (16--19) THEN
    MP_TAC(SPECL [`read events s19`;`pk:int32`;`word_add sp (word 32):int32`;inst `packed:num`;`n:num`;m;`pc:num`] compare) THEN
    ASM_REWRITE_TAC[ARITH_RULE(inst `0 < packed /\ packed < 2 EXP 32`)] THEN
    RISCV_BIGSTEP_TAC exec "s20" THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    RV32_IMAGE_STEPS_TAC exec (21--25) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` 26 THEN
    call "wipe" 26 [] THEN
    RV32_IMAGE_STEPS_TAC exec (28--(wipe2-1)) THEN RV32_JALR_STEP_TAC exec `word(pc+plt_memset):int32` wipe2 THEN
    call "wipe" wipe2 [] THEN RV32_IMAGE_STEPS_TAC exec [wipe2+2] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM (NUM_REDUCE_CONV `2 EXP 12`)] THEN
    ASM_SIMP_TAC[CHECKPK_REENCODE] THEN
    ASM_CASES_TAC (inst `!i. i < nc ==> (n DIV 2 EXP (12*i)) MOD 2 EXP 12 < 3329`) THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,body = dest_exists w in EXISTS_TAC (rhs(el 1 (conjuncts body)))) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ITLIST; GSYM APPEND_ASSOC; APPEND; APPEND_NIL] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let ENC_DERAND_K2_GATE_PROOF () = ENC_GATE_RULE 2 0x97e8 0x9a18 ENC_DERAND_K2_EXEC ENC_DERAND_K2_COMPARE
  MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_TOBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let ENC_DERAND_K2_GATE = assuming_proofs ENC_DERAND_K2_GATE_PROOF;;
let ENC_DERAND_K3_GATE_PROOF () = ENC_GATE_RULE 3 0xcb30 0xcd60 ENC_DERAND_K3_EXEC ENC_DERAND_K3_COMPARE
  MLKEM_NATIVE_POLYVEC_FROMBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_TOBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let ENC_DERAND_K3_GATE = assuming_proofs ENC_DERAND_K3_GATE_PROOF;;
let ENC_DERAND_K4_GATE_PROOF () = ENC_GATE_RULE 4 0x4524 0x4758 ENC_DERAND_K4_EXEC ENC_DERAND_K4_COMPARE
  MLKEM_NATIVE_POLYVEC_FROMBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_REDUCE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  MLKEM_NATIVE_POLYVEC_TOBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let ENC_DERAND_K4_GATE = assuming_proofs ENC_DERAND_K4_GATE_PROOF;;
