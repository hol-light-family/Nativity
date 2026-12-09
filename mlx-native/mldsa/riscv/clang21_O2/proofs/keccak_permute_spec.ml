(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_code_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccakf1600_pair_slice_spec.ml";;

needs "lib/riscv/keccak_xor.ml";;

needs "lib/riscv/calls.ml";;

needs "lib/riscv/image_lift.ml";;

needs "lib/riscv/keccak_f1600.ml";;

let MLDSA_RV32_PERM_EXEC = MLDSA_SIGNING_EXEC "mldsa_keccakf1600_permute"
  (layout_range "mldsa_keccakf1600_permute");;

(* The callee's statement uses a PC relative to the first byte of the pair
   and can therefore be applied at every iteration in the ML-DSA image. *)
let MLDSA_RV32_SEGMENT_PAIR =
  let mc = rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_permute_mc in
  let bytes = (RAND_CONV(REWR_CONV mc) THENC SUB_LIST_CONV) rv32_keccak_pair_slice in
  RISCV_SEGMENT_CODE_RULE rv32im_mldsa_multilevel_O2_load1 0x4440 bytes (0x5190,0x66b0);;

let MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?f_events. !e a (S:1600 word) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\
        aligned 4 a /\
        PAIRWISE nonoverlapping [(a,200); (word_sub stackpointer (word 288),288); (word pc,libmldsa_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word(pc + mldsa_keccakf1600_permute) /\
                  read SP s = stackpointer /\ read RA s = returnaddress /\
                  C_ARGUMENTS [a] s /\
                  read (memory :> wbytes a) s = S /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> wbytes a) s = keccak_f1600 S /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc (word_sub stackpointer (word 288)) returnaddress /\
                     memaccess_inbounds e2
                        [a,200; word_sub stackpointer (word 288),288;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192]
                        [a,200; word_sub stackpointer (word 288),288]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(a,200); memory :> bytes(word_sub stackpointer (word 288),288)])`;;

(* The prologue and epilogue address only the adjusted stack and the caller's
   state. Read their memory events from the same checked decode table. *)
let mldsa_keccak_mem_events lo hi =
  let event i =
    let th = option_get((snd MLDSA_RV32_PERM_EXEC).(lo+4*i)) in
    match strip_comb(rand(rand(snd(strip_forall(concl th))))) with
    | Const(op,_),[_;base;imm] when op="riscv_LW" || op="riscv_SW" ->
      let ptr = if base = `SP` then `sp:int32` else if base = `A0` then `a:int32`
                else failwith "unexpected Keccak prologue or epilogue base" in
      let addr = list_mk_icomb "word_add" [ptr;imm] in
      Some(mk_comb((if op="riscv_LW" then `EventLoad:int32#num->32 address_uarch_event`
                    else `EventStore:int32#num->32 address_uarch_event`),mk_pair(addr,`4`)))
    | _ -> None in
  mk_list(List.filter_map event (rev(0--((hi-lo)/4-1))),`:32 address_uarch_event`);;

let mldsa_keccak_prologue = new_definition(mk_eq(
  `mldsa_keccak_prologue (a:int32) (sp:int32):(32 address_uarch_event)list`,
  mldsa_keccak_mem_events (layout "mldsa_keccakf1600_permute") 0x5190));;

let mldsa_keccak_epilogue = new_definition(mk_eq(
  `mldsa_keccak_epilogue (a:int32) (sp:int32):(32 address_uarch_event)list`,
  mldsa_keccak_mem_events 0x66b8 0x6840));;

let mldsa_keccak_iteration = new_definition
 `mldsa_keccak_iteration (sp:int32) pc i =
   APPEND (if i+1 < 12 then
             [EventJump(word(pc+0x66b4),word(pc+0x5190),T);
              EventJump(word(pc+0x66b0),word(pc+0x66b4),F)]
           else [EventJump(word(pc+0x66b0),word(pc+0x66b8),T)])
          (rv32_keccak_pair_trace sp (word_add (word(pc + rodata_mld_KeccakF_RoundConstants)) (word(16*i+8))))`;;

let mldsa_keccak_permute_trace = new_definition
 `mldsa_keccak_permute_trace a pc sp ra =
    CONS (EventJump(word(pc+0x6840),ra,T))
     (APPEND (mldsa_keccak_epilogue a sp)
      (APPEND (ENUMERATEL 12 (mldsa_keccak_iteration sp pc))
              (mldsa_keccak_prologue a sp)))`;;

let MLDSA_KECCAK_SAVED = map (fun i -> mk_var("saved" ^ string_of_int i,`:int32`)) (0--11);;

let mldsa_keccak_perm_inv =
  let saved = map2 (fun i v -> vsubst [mk_small_numeral(280-4*i),`off:num`;v,`v:int32`]
           `read (memory :> bytes32(word_add sp (word off))) s = v`) (0--11) MLDSA_KECCAK_SAVED in
  let s = `s:riscvstate` in
  mk_abs(`i:num`,mk_abs(s,list_mk_conj (saved @
    [`read SP s = sp`;`read (memory :> bytes32(word_add sp (word 284))) s = ra`;
     `read (memory :> bytes32(word_add sp (word 8))) s = a`;
     `read (memory :> bytes32(word_add sp (word 12))) s = word(pc + rodata_mld_KeccakF_RoundConstants):int32`;
     `read (memory :> bytes32(word_add sp (word 232))) s =
       word_add (word(pc + rodata_mld_KeccakF_RoundConstants)) (word(16*i+8)):int32`;
     `read (memory :> bytes(word(pc + rodata_mld_KeccakF_RoundConstants),192)) s = num_of_wordlist round_constants`;
     `rv32_keccak_pair_lanes sp (keccak (2*i) A) s`;
     `read events s = APPEND (ENUMERATEL i (mldsa_keccak_iteration sp pc)) (APPEND (mldsa_keccak_prologue a sp) e)`])));;

let MLDSA_KECCAK_PERM_INIT_TAC =
  EXISTS_TAC `mldsa_keccak_permute_trace` THEN MAP_EVERY X_GEN_TAC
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
       [`aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`;p;
        `read (memory :> bytes(word(pc + rodata_mld_KeccakF_RoundConstants),192)) s = num_of_wordlist round_constants`;tail]))) THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED; RISCV_PAGE_ALIGNED_PC;
                    MLDSA_NATIVE_KECCAKF1600_CLANG21_O2_ROUND_CONSTANTS]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (sp:int32,288) (word(pc + rodata_mld_KeccakF_RoundConstants),192) /\
                nonoverlapping (a:int32,200) (word(pc + rodata_mld_KeccakF_RoundConstants),192)`
               STRIP_ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD] THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  MAP_EVERY (fun i -> ENSURES_PRESERVED_TAC ("saved" ^ string_of_int i)
                      (parse_term("S" ^ string_of_int i))) (0--11) THEN
  ENSURES_WHILE_UP2_TAC `12` `pc+0x5190` `pc+0x66b8` mldsa_keccak_perm_inv THEN
  REPEAT CONJ_TAC THENL [ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC];;

let MLDSA_KECCAK_PROLOGUE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:riscvstate`; `a:int32`; `A:int64 list`] RV32_KECCAK_MEMORY_LANES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  RV32_IMAGE_STEPS_TAC MLDSA_RV32_PERM_EXEC (1--103) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; keccak; ADD_CLAUSES; ENUMERATEL; APPEND;
                  rv32_keccak_pair_lanes; mldsa_keccak_prologue; WORD_ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_REDUCE_CONV;;

let MLDSA_KECCAK_APPLY_PAIR_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:riscvstate`;`word(pc + rodata_mld_KeccakF_RoundConstants):int32`;`i:num`]
         RV32_KECCAK_PAIR_CONSTANTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SPECL [`s0:riscvstate`;`pc:num`] MLDSA_RV32_SEGMENT_PAIR)) THEN
  MP_TAC(SPECL [`read events s0`;`pc+0x5190:num`;`sp:int32`;
                `word_add (word(pc + rodata_mld_KeccakF_RoundConstants)) (word(16*i+8)):int32`;
                `word(pc + rodata_mld_KeccakF_RoundConstants):int32`;
                `EL (2*i) round_constants`;`EL (2*i+1) round_constants`;`keccak (2*i) A`] RV32_KECCAK_PAIR_SLICE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LENGTH_KECCAK] THEN REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_EXTENDED_TAC;
      REWRITE_TAC[GSYM WORD_ADD; ALIGNED_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      CONJ_TAC THENL [EXISTS_TAC `1073741824`; EXISTS_TAC `k+4*i+840`] THEN ARITH_TAC;
      REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[WORD_RULE `word_sub (word_add t (word(16*i+8))) (word 8):int32 =
                             word_add t (word(16*i))`] THEN NONOVERLAPPING_TAC];
    ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN RISCV_BIGSTEP_TAC MLDSA_RV32_PERM_EXEC "s1"];;

let MLDSA_KECCAK_BRANCH_TAC =
  FIRST_X_ASSUM(fun th -> if rand(concl th) = `s1:riscvstate` then
    MAP_EVERY ASSUME_TAC (CONJUNCTS (GEN_REWRITE_RULE I [rv32_keccak_pair_lanes] th))
    else failwith "pair") THEN
  SUBGOAL_THEN `(word_add (word_add (word(pc + rodata_mld_KeccakF_RoundConstants)) (word(16*i+8))) (word 16):int32 =
    word_add (word(pc + rodata_mld_KeccakF_RoundConstants)) (word 200) <=> ~(i+1<12))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RV32_KECCAK_LOOP_TEST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i+1<12` THEN ASM_REWRITE_TAC[] THEN
  RV32_IMAGE_STEPS_TAC MLDSA_RV32_PERM_EXEC [2];;

let MLDSA_KECCAK_BRANCH_REWRITE_TAC = FIRST_ASSUM(fun th ->
    if concl th = `i+1<12` || concl th = `~(i+1<12)` then
      RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `12 <= i+1 <=> ~(i+1<12)`;th]) THEN ASSUME_TAC th
    else failwith "loop guard");;

let MLDSA_KECCAK_ITER_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `12 <= i+1 <=> ~(i+1<12)`;
      ARITH_RULE `2*(i+1)=(2*i+1)+1`; keccak; rv32_keccak_pair_lanes;
      ENUMERATEL_ADD1; mldsa_keccak_iteration; APPEND; GSYM APPEND_ASSOC;
      WORD_RULE `word_add t (word(16*(i+1)+8)):int32 =
        word_add (word_add t (word(16*i+8))) (word 16)`];;

let MLDSA_KECCAK_EPILOGUE_TAC =
  REWRITE_TAC[rv32_keccak_pair_lanes; ARITH_RULE `2*12=24`] THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC MLDSA_RV32_PERM_EXEC (1--99) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RV32_KECCAK_MEMORY_LANES; LENGTH_KECCAK];;

let MLDSA_KECCAK_ITER_INBOUNDS_STMT =
 `!n a sp pc. n <= 12 ==>
    memaccess_inbounds (ENUMERATEL n (mldsa_keccak_iteration sp pc))
      [a,200;sp,288;word(pc + rodata_mld_KeccakF_RoundConstants),192] [a,200;sp,288]`;;

let MLDSA_KECCAK_ITER_INBOUNDS = assume_spec MLDSA_KECCAK_ITER_INBOUNDS_STMT;;

let MLDSA_KECCAK_TRACE_INBOUNDS_STMT =
 `!a sp pc ra. memaccess_inbounds (mldsa_keccak_permute_trace a pc sp ra)
                   [a,200;sp,288;word(pc + rodata_mld_KeccakF_RoundConstants),192] [a,200;sp,288]`;;

let MLDSA_KECCAK_TRACE_INBOUNDS = assume_spec MLDSA_KECCAK_TRACE_INBOUNDS_STMT;;

let MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
