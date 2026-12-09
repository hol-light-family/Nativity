(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/keccakf1600_extract_bytes.ml";;

needs "mldsa/riscv/clang21_O2/keccakf1600_xor_bytes.ml";;

needs "lib/riscv/steps.ml";;

needs "lib/riscv/keccak_xor.ml";;

needs "riscv/proofs/consttime.ml";;

needs "lib/riscv/image_lift.ml";;

needs "mldsa/riscv/clang21_O2/libmldsa.ml";;

(* Both routines are stated at an arbitrary instruction address. Image
   proofs supply the loading implication for the exact function bytes. *)
let MLDSA_KECCAK_EXTRACT_SYMBOL_STMT =
 `?f_events. !e a d off len (S:1600 word) pc returnaddress.
        aligned 4 returnaddress /\
        off + len <= 200 /\ nonoverlapping (d,len) (a,200) /\
        nonoverlapping (d,len) (word pc,36)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word pc) rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_extract_bytes_mc /\
                  read PC s = word pc /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [a; d; word off; word len] s /\
                  read (memory :> wbytes a) s = S /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(d,len)) s = val S DIV 2 EXP (8 * off) MOD 2 EXP (8 * len) /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a d off len pc returnaddress /\
                     memaccess_inbounds e2
                        [word_add a (word off),len; d,len]
                        [d,len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(d,len)])`;;

let MLDSA_KECCAK_XOR_SYMBOL_STMT =
 `?f_events. !e a d off len (S:1600 word) m pc returnaddress.
        aligned 4 returnaddress /\
        off + len <= 200 /\ nonoverlapping (d,len) (a,200) /\
        nonoverlapping (word_add a (word off),len) (word pc,48)
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word pc) rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_xor_bytes_mc /\
                  read PC s = word pc /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [a; d; word off; word len] s /\
                  read (memory :> bytes(d,len)) s = m /\
                  read (memory :> wbytes a) s = S /\ read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> wbytes a) s = word_xor S (word(2 EXP (8*off)*m)) /\
                  (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a d off len pc returnaddress /\
                     memaccess_inbounds e2
                        [word_add a (word off),len; d,len]
                        [word_add a (word off),len]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(word_add a (word off),len)])`;;

let MLDSA_EXTRACT_EXEC = RISCV_MK_EXEC_RULE rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_extract_bytes_mc;;

let mldsa_keccak_extract_iter = new_definition
 `mldsa_keccak_extract_iter (a:int32) (d:int32) off len pc i =
    [EventJump(word(pc+28),word(if i+1 < len then pc+12 else pc+32),(i+1 < len));
     EventStore(word_add d (word i),1); EventLoad(word_add a (word(off+i)),1)]`;;

let mldsa_keccak_extract_trace = new_definition
 `mldsa_keccak_extract_trace a d off len pc (ra:int32) =
    CONS (EventJump(word(pc+32),ra,T))
     (APPEND (ENUMERATEL len (mldsa_keccak_extract_iter a d off len pc))
        [EventJump(word(pc),word(if len=0 then pc+32 else pc+4),(len=0))])`;;

let MLDSA_EXTRACT_INBOUNDS_STMT =
 `!n a d off len pc. n <= len ==>
      memaccess_inbounds (ENUMERATEL n (mldsa_keccak_extract_iter a d off len pc))
                         [word_add a (word off),len; d,len] [d,len]`;;

let MLDSA_EXTRACT_INBOUNDS = assume_spec MLDSA_EXTRACT_INBOUNDS_STMT;;

let MLDSA_EXTRACT_BRANCH_STMT =
 `!d:int32 i len. i < len /\ len <= 200 ==>
    (~(word_add (word_add d (word i)) (word 1) = word_add d (word len))
     <=> i+1 < len)`;;

let MLDSA_EXTRACT_BRANCH = assume_spec MLDSA_EXTRACT_BRANCH_STMT;;

let MLDSA_EXTRACT_INV =
 `\i s. read RA s = returnaddress /\
         read A0 s = word_add a (word(off+i)) /\
         read A1 s = word_add d (word i) /\ read A3 s = word_add d (word len) /\
         read (memory :> bytes(a,200)) s = val(S:1600 word) /\
         read (memory :> bytes(d,i)) s = val S DIV 2 EXP (8*off) MOD 2 EXP (8*i) /\
         read events s = APPEND (ENUMERATEL i (mldsa_keccak_extract_iter a d off len pc))
              (CONS (EventJump(word(pc),word(pc+4),F)) e)`;;

let MLDSA_EXTRACT_INIT_TAC =
  EXISTS_TAC `mldsa_keccak_extract_trace` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; KECCAK_READ_STATE] THEN
  SUBGOAL_THEN `(word len:int32 = word 0 <=> len = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `off+len <= 200 ==> len < 2 EXP 32`]; ALL_TAC] THEN
  ASM_CASES_TAC `len = 0`;;

let MLDSA_EXTRACT_EMPTY_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC MLDSA_EXTRACT_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL; MULT_CLAUSES; EXP; MOD_1;
                  mldsa_keccak_extract_trace; ENUMERATEL; APPEND] THEN
  EXISTS_TAC `[EventJump(word(pc+32),returnaddress:int32,T);
               EventJump(word(pc),word(pc+32),T)]` THEN
  REWRITE_TAC[APPEND; memaccess_inbounds_def; ALL];;

let MLDSA_LBU_SB_STMT =
 `!x:byte. word_zx (word_zx x:int32):byte = x`;;

let MLDSA_LBU_SB = assume_spec MLDSA_LBU_SB_STMT;;

let MLDSA_KECCAK_EXTRACT_SYMBOL_FULL = assume_spec MLDSA_KECCAK_EXTRACT_SYMBOL_STMT;;

let MLDSA_XOR_EXEC = RISCV_MK_EXEC_RULE rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_xor_bytes_mc;;

let mldsa_keccak_xor_iter = new_definition
 `mldsa_keccak_xor_iter (a:int32) (d:int32) off len pc i =
    [EventJump(word(pc+40),word(if i+1 < len then pc+16 else pc+44),(i+1 < len));
     EventStore(word_add a (word(off+i)),1); EventLoad(word_add a (word(off+i)),1);
     EventLoad(word_add d (word i),1)]`;;

let mldsa_keccak_xor_trace = new_definition
 `mldsa_keccak_xor_trace a d off len pc (ra:int32) =
    CONS (EventJump(word(pc+44),ra,T))
     (APPEND (ENUMERATEL len (mldsa_keccak_xor_iter a d off len pc))
        [EventJump(word(pc),word(if len=0 then pc+44 else pc+4),(len=0))])`;;

let MLDSA_KECCAK_XOR_INBOUNDS_STMT =
 `!n a d off len pc. n <= len ==>
      memaccess_inbounds (ENUMERATEL n (mldsa_keccak_xor_iter a d off len pc))
                         [word_add a (word off),len; d,len] [word_add a (word off),len]`;;

let MLDSA_KECCAK_XOR_INBOUNDS = assume_spec MLDSA_KECCAK_XOR_INBOUNDS_STMT;;

let MLDSA_XOR_INV =
 `\i s. read RA s = returnaddress /\ read A0 s = word_add a (word(off+len)) /\
    read A1 s = word_add d (word i) /\ read A4 s = word_add a (word(off+i)) /\
    read (memory :> bytes(d,len)) s = m /\
    read (memory :> bytes(a,off+i)) s =
      val(word_xor (S:1600 word) (word(2 EXP (8*off)*m))) MOD 2 EXP (8*(off+i)) /\
    read (memory :> bytes(word_add a (word(off+i)),200-(off+i))) s = val S DIV 2 EXP (8*(off+i)) /\
    read events s = APPEND (ENUMERATEL i (mldsa_keccak_xor_iter a d off len pc))
       (CONS (EventJump(word(pc),word(pc+4),F)) e)`;;

let MLDSA_XOR_INIT_TAC =
  EXISTS_TAC `mldsa_keccak_xor_trace` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; MAYCHANGE_REGS_PERMITTED_BY_ABI; KECCAK_READ_STATE] THEN
  SUBGOAL_THEN `(word len:int32 = word 0 <=> len = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `off+len <= 200 ==> len < 2 EXP 32`]; ALL_TAC] THEN
  ASM_CASES_TAC `len = 0`;;

let MLDSA_XOR_EMPTY_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ENSURES_INIT_TAC "s0" THEN
  RV32_IMAGE_STEPS_TAC MLDSA_XOR_EXEC (1--2) THEN ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `m=0` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; WORD_XOR_0; mldsa_keccak_xor_trace; ENUMERATEL; APPEND] THEN
  EXISTS_TAC `[EventJump(word(pc+44),returnaddress:int32,T);
               EventJump(word(pc),word(pc+44),T)]` THEN
  REWRITE_TAC[APPEND; memaccess_inbounds_def; ALL];;

let MLDSA_XOR_PROLOGUE_TAC =
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`a:int32`;`S:1600 word`;`m:num`;`off:num`;`s0:riscvstate`] RV32_XOR_START) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  RV32_IMAGE_STEPS_TAC MLDSA_XOR_EXEC (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0; ENUMERATEL; APPEND; GSYM WORD_ADD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;;

let MLDSA_XOR_STEP_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+i:num`;`s0:riscvstate`] RV32_XOR_LOAD8) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`d:int32`;`len:num`;`m:num`;`i:num`;`s0:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int32`;`val(S:1600 word)`;`off+i:num`;`off+(i+1):num`;`s0:riscvstate`] RV32_XOR_REST) THEN
  ASM_REWRITE_TAC[ARITH_RULE `off+i<=off+(i+1)`] THEN DISCH_TAC THEN
  RV32_IMAGE_STEPS_TAC MLDSA_XOR_EXEC (1--7) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RV32_XOR_BRANCH];;

let MLDSA_KECCAK_XOR_SYMBOL_FULL = assume_spec MLDSA_KECCAK_XOR_SYMBOL_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/keccak_code_spec.ml";;

let mldsa_keccak_byte_image_full leaf code len =
  let f,body = dest_exists(concl leaf) in
  let vs,run = strip_forall body in
  let cond,call = dest_imp run in
  let h,args = strip_comb call in
  let s,pre = dest_abs(el 1 args) in
  let pc = `pc:num` and names = [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] in
  let loaded = concl(SPECL (s::pc::names) code) in
  let image = rand(lhand loaded) and entry = lhand(rand loaded) in
  let image_pre = mk_abs(s,mk_conj(image,subst [entry,`word pc:int32`] (rand pre))) in
  let domain = subst [`word pc:int32,libmldsa_size`,mk_pair(`word pc:int32`,mk_small_numeral len)] cond in
  let stmt = mk_exists(f,list_mk_forall(vs @ names,
    mk_imp(mk_conj(`aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32`,domain),
           list_mk_comb(h,[hd args;image_pre;el 2 args;el 3 args])))) in
  prove(stmt,RISCV_IMAGE_SUBROUTINE_TAC leaf code);;

let MLDSA_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_keccak_byte_image_full MLDSA_KECCAK_EXTRACT_SYMBOL_FULL MLDSA_KECCAKF1600_EXTRACT_CODE 36);;

let MLDSA_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_keccak_byte_image_full MLDSA_KECCAK_XOR_SYMBOL_FULL MLDSA_KECCAKF1600_XOR_CODE 48);;
