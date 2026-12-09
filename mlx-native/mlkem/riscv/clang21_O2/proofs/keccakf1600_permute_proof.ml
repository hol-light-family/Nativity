(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_spec.ml";;
needs "lib/riscv/steps.ml";;
needs "lib/riscv/image_lift.ml";;
needs "lib/riscv/keccak_f1600.ml";;

let MLKEM_NATIVE_KECCAKF1600_CLANG21_O2_ROUND_CONSTANTS =
  let offset = layout "rodata_mlk_KeccakF_RoundConstants" in
  let slice = ISPECL [`s:riscvstate`; `word pc:int32`; `rv32im_mlkem_multilevel_O2_load0`;
                      mk_small_numeral offset; `192`] BYTES_LOADED_SUB_LIST in
  let slice_th = (RAND_CONV(REWR_CONV rv32im_mlkem_multilevel_O2_load0) THENC SUB_LIST_CONV)
                   (rand(rand(concl slice))) in
  let bytes = rhs(concl slice_th) in
  let len = LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,bytes)) in
  let number = prove
   (mk_eq(mk_comb(`num_of_bytelist`,bytes),`num_of_wordlist round_constants`),
    REWRITE_TAC[round_constants; num_of_bytelist; num_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!s pc addr_memcpy addr_memset addr_randombytes.
       ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
       ==> read (memory :> bytes(word(pc + rodata_mlk_KeccakF_RoundConstants),192)) s =
           num_of_wordlist round_constants`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32im_mlkem_multilevel_O2_image; ALL; ADD_CLAUSES] THEN
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP RISCV_BYTES_LOADED_NUM o MATCH_MP slice) THEN
    REWRITE_TAC[slice_th; len; number; GSYM WORD_ADD]);;

needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_events.ml";;

let RV32_KECCAK_SAVED = map (fun i -> mk_var("saved" ^ string_of_int i,`:int32`)) (0--11);;
let rv32_keccak_perm_inv =
  let saved = map2 (fun i v -> vsubst [mk_small_numeral(280-4*i),`off:num`;v,`v:int32`]
           `read (memory :> bytes32(word_add sp (word off))) s = v`) (0--11) RV32_KECCAK_SAVED in
  let s = `s:riscvstate` in
  mk_abs(`i:num`,mk_abs(s,list_mk_conj (saved @
    [`read SP s = sp`;`read (memory :> bytes32(word_add sp (word 284))) s = ra`;
     `read (memory :> bytes32(word_add sp (word 8))) s = a`;
     `read (memory :> bytes32(word_add sp (word 12))) s = word(pc+rodata_mlk_KeccakF_RoundConstants):int32`;
     `read (memory :> bytes32(word_add sp (word 232))) s =
       word_add (word(pc+rodata_mlk_KeccakF_RoundConstants)) (word(16*i+8)):int32`;
     `read (memory :> bytes(word(pc+rodata_mlk_KeccakF_RoundConstants),192)) s = num_of_wordlist round_constants`;
     `rv32_keccak_pair_lanes sp (keccak (2*i) A) s`;
     `read events s = APPEND (ENUMERATEL i (rv32_keccak_iteration sp pc)) (APPEND (rv32_keccak_prologue a sp) e)`])));;

let RV32_KECCAK_PERM_INIT_TAC =
  EXISTS_TAC `rv32_keccak_permute_trace` THEN MAP_EVERY X_GEN_TAC
    [`e:(32 address_uarch_event)list`;`a:int32`;`S:1600 word`;`pc:num`; `addr_memcpy:num`;
     `addr_memset:num`;`addr_randombytes:num`] THEN WORD_FORALL_OFFSET_TAC 288 THEN
  MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
  REWRITE_TAC[PAIRWISE; ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI;
              KECCAK_READ_STATE; RV32_KECCAK_FINAL_STATE] THEN STRIP_TAC THEN
  ABBREV_TAC `A:int64 list = wordlist_of_num 25 (val(S:1600 word))` THEN
  SUBGOAL_THEN `LENGTH(A:int64 list) = 25 /\ num_of_wordlist A = val(S:1600 word)`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[LENGTH_WORDLIST_OF_NUM; KECCAK_NUM_WORDLIST_STATE]; ALL_TAC] THEN
  W(fun (_,w) ->
    let s,pre = dest_abs(rand(rator(rator w))) in
    let _,rest = dest_conj pre in let p,tail = dest_conj rest in
    ENSURES_PRECONDITION_TAC(mk_abs(s,list_mk_conj
       [`aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1`;p;
        `read (memory :> bytes(word(pc+rodata_mlk_KeccakF_RoundConstants),192)) s = num_of_wordlist round_constants`;tail]))) THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED; RISCV_PAGE_ALIGNED_PC;
                    MLKEM_NATIVE_KECCAKF1600_CLANG21_O2_ROUND_CONSTANTS]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (sp:int32,288) (word(pc+rodata_mlk_KeccakF_RoundConstants),192) /\
                nonoverlapping (a:int32,200) (word(pc+rodata_mlk_KeccakF_RoundConstants),192)`
               STRIP_ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD] THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun i -> ENSURES_PRESERVED_TAC ("saved" ^ string_of_int i)
                      (parse_term("S" ^ string_of_int i))) (0--11) THEN
  ENSURES_WHILE_UP2_TAC `12` `pc+0x6d60` `pc+0x8288` rv32_keccak_perm_inv THEN
  REPEAT CONJ_TAC THENL [ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC];;

let RV32_KECCAK_PROLOGUE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:riscvstate`; `a:int32`; `A:int64 list`] RV32_KECCAK_MEMORY_LANES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC (1--103) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; keccak; ADD_CLAUSES; ENUMERATEL; APPEND;
                  rv32_keccak_pair_lanes; rv32_keccak_prologue; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV;;

let RV32_KECCAK_APPLY_PAIR_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:riscvstate`;`word(pc+rodata_mlk_KeccakF_RoundConstants):int32`;`i:num`]
         RV32_KECCAK_PAIR_CONSTANTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`read events s0`;`pc:num`;`sp:int32`;
                `word_add (word(pc+rodata_mlk_KeccakF_RoundConstants)) (word(16*i+8)):int32`;
                `word(pc+rodata_mlk_KeccakF_RoundConstants):int32`;
                `EL (2*i) round_constants`;`EL (2*i+1) round_constants`;`keccak (2*i) A`] RV32_KECCAK_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LENGTH_KECCAK] THEN REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;
      REWRITE_TAC[GSYM WORD_ADD; ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      CONJ_TAC THENL [EXISTS_TAC `1073741824`; EXISTS_TAC `k+4*i+394`] THEN ARITH_TAC;
      NONOVERLAPPING_TAC;
      REWRITE_TAC[WORD_RULE `word_sub (word_add t (word(16*i+8))) (word 8):int32 =
                             word_add t (word(16*i))`] THEN NONOVERLAPPING_TAC];
    ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC "s1"];;

let RV32_KECCAK_BRANCH_TAC =
  FIRST_X_ASSUM(fun th -> if rand(concl th) = `s1:riscvstate` then
    MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [rv32_keccak_pair_lanes] th))
    else failwith "pair") THEN
  SUBGOAL_THEN `(word_add (word_add (word(pc+1568)) (word(16*i+8))) (word 16):int32 =
    word_add (word(pc+1568)) (word 200) <=> ~(i+1<12))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RV32_KECCAK_LOOP_TEST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i+1<12` THEN ASM_REWRITE_TAC[] THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC [2];;
let RV32_KECCAK_BRANCH_REWRITE_TAC = FIRST_ASSUM(fun th ->
    if concl th = `i+1<12` || concl th = `~(i+1<12)` then
      RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `12 <= i+1 <=> ~(i+1<12)`;th]) THEN ASSUME_TAC th
    else failwith "loop guard");;

let RV32_KECCAK_ITER_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `12 <= i+1 <=> ~(i+1<12)`;
      ARITH_RULE `2*(i+1)=(2*i+1)+1`; keccak; rv32_keccak_pair_lanes;
      ENUMERATEL_ADD1; rv32_keccak_iteration; APPEND; GSYM APPEND_ASSOC;
      WORD_RULE `word_add t (word(16*(i+1)+8)):int32 =
        word_add (word_add t (word(16*i+8))) (word 16)`];;

let RV32_KECCAK_EPILOGUE_TAC =
  REWRITE_TAC[rv32_keccak_pair_lanes; ARITH_RULE `2*12=24`] THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC (1--99) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RV32_KECCAK_MEMORY_LANES; LENGTH_KECCAK];;

let RV32_KECCAK_ITER_INBOUNDS = prove
 (`!n a sp pc. n <= 12 ==>
    memaccess_inbounds (ENUMERATEL n (rv32_keccak_iteration sp pc))
      [a,200;sp,288;word(pc+rodata_mlk_KeccakF_RoundConstants),192] [a,200;sp,288]`,
  INDUCT_TAC THENL [REWRITE_TAC[ENUMERATEL; memaccess_inbounds_def; ALL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ENUMERATEL; MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
   [REWRITE_TAC[rv32_keccak_iteration; MEMACCESS_INBOUNDS_APPEND] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC;
      MATCH_MP_TAC RV32_KECCAK_PAIR_INBOUNDS THEN ASM_ARITH_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let RV32_KECCAK_TRACE_INBOUNDS = prove
 (`!a sp pc ra. memaccess_inbounds (rv32_keccak_permute_trace a pc sp ra)
                   [a,200;sp,288;word(pc+rodata_mlk_KeccakF_RoundConstants),192] [a,200;sp,288]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_keccak_permute_trace] THEN GEN_REWRITE_TAC I [MEMACCESS_INBOUNDS_CONS] THEN
  SIMP_TAC[MEMACCESS_INBOUNDS_APPEND; RV32_KECCAK_ITER_INBOUNDS; LE_REFL] THEN
  REWRITE_TAC[rv32_keccak_prologue; rv32_keccak_epilogue] THEN
  REPEAT CONJ_TAC THEN DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC);;

needs "lib/riscv/full.ml";;

let MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_KECCAK_PERM_INIT_TAC THENL
   [RV32_KECCAK_PROLOGUE_TAC;
    RV32_KECCAK_APPLY_PAIR_TAC THEN RV32_KECCAK_BRANCH_TAC THEN
    RV32_KECCAK_BRANCH_REWRITE_TAC THENL
     [RV32_IMAGE_STEPS_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC [3];
      ALL_TAC] THEN RV32_KECCAK_ITER_END_TAC;
    RV32_KECCAK_EPILOGUE_TAC THEN EXISTS_TAC `rv32_keccak_permute_trace a pc sp ra` THEN
    REWRITE_TAC[RV32_KECCAK_TRACE_INBOUNDS; rv32_keccak_permute_trace;
                rv32_keccak_epilogue; APPEND; GSYM APPEND_ASSOC; WORD_ADD_0]]);;

let MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RISCV_CORRECT_OF_FULL_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RISCV_SAFE_OF_FULL_TAC MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
