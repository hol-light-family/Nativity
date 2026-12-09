(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/shake256_32_spec.ml";;
needs "mlkem/riscv/clang21_O2/shake256.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;

let RV32_SHAKE256_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
   rv32im_mlkem_multilevel_O2_mlkem_shake256_mc (layout_range "mlkem_shake256");;

let RV32_SHAKE256_BUFFER = prove
 (`!lo:int32. aligned 16 lo ==>
    word_and (word_add lo (word 336)) (word 4294967264) =
       (if aligned 32 (word_add lo (word 304)) then word_add lo (word 336) else word_add lo (word 320))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `word_add lo (word 304):int32` CHECKPK2_BUFFER_ADDRESS) THEN
  ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN COND_CASES_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add lo (word 304)) (word 32):int32 = word_add lo (word 336)`;
              WORD_RULE `word_add (word_add lo (word 304)) (word 16):int32 = word_add lo (word 320)`]);;

let RV32_SHAKE256_SINGLEBLOCK_TRACE outlen =
  vsubst [mk_small_numeral outlen,`outlen:num`]
 `\(m:int32) (out:int32) (len:num) pc (lo:int32) (ra:int32).
    let buf = word_and (word_add lo (word 336)) (word 4294967264) in
    ITLIST APPEND
    [[EventJump(word(pc+0x639c),ra,T);
      EventLoad(word_add lo (word 572),4);EventLoad(word_add lo (word 576),4);
      EventLoad(word_add lo (word 580),4);EventLoad(word_add lo (word 584),4);EventLoad(word_add lo (word 588),4)];
     fclear pc buf (word 0:int32) (word 224:int32) (word(pc+0x6380):int32);
     [EventJump(word(pc+0x637c),word(pc+plt_memset),T);
      EventJump(word(pc+0x63c0),word(pc+0x6368),T)];
     fextract buf out 0 (outlen:num) pc (word(pc+0x63b8):int32);
     [EventJump(word(pc+0x63b4),word(pc+mlkem_keccakf1600_extract_bytes),T);
      EventJump(word(pc+0x63d8),word(pc+0x63a0),T)];
     fperm buf pc (word_sub buf (word 288)) (word(pc+0x63d0):int32);
     [EventJump(word(pc+0x63cc),word(pc+mlkem_keccakf1600_permute),T);
      EventJump(word(pc+0x6364),word(pc+0x63c4),T)];
     fabsorb buf 136 m len 31 pc (word_sub buf (word 320)) (word(pc+0x6364):int32);
     [EventJump(word(pc+0x6360),word(pc+mlk_keccak_absorb_once),T);
      EventStore(word_add lo (word 572),4);EventStore(word_add lo (word 576),4);
      EventStore(word_add lo (word 580),4);EventStore(word_add lo (word 584),4);EventStore(word_add lo (word 588),4)]] []`;;

let RV32_SHAKE256_SINGLEBLOCK_INIT_TAC safe =
  MAP_EVERY X_GEN_TAC [`out:int32`;`m:int32`; (if safe then `inlen:num` else `inp:byte list`);
       `pc:num`;`addr_memcpy:num`;`addr_randombytes:num`] THEN WORD_FORALL_OFFSET_TAC 592 THEN
  MAP_EVERY X_GEN_TAC [`lo:int32`;`ra:int32`] THEN
  REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN MAP_EVERY (fun i -> ENSURES_PRESERVED_TAC ("saved"^string_of_int i)
     (parse_term("S"^string_of_int i))) (0--3) THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
    (CONJ (MATCH_MP RISCV_PAGE_ALIGNED_PC (ASSUME `aligned 4096 (word pc:int32)`)) th))) THEN
  RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
  MP_TAC(SPEC `lo:int32` RV32_SHAKE256_BUFFER) THEN ANTS_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN DISCH_TAC THEN RV32_IMAGE_STEPS_TAC RV32_SHAKE256_EXEC (1--14) THEN
  RV32_JALR_STEP_TAC RV32_SHAKE256_EXEC `word(pc+mlk_keccak_absorb_once):int32` 15;;

let RV32_SHAKE256_STATE = `keccak_absorb_once_state 136 31 (LENGTH inp) (num_of_bytelist inp)`;;
let RV32_SHAKE256_STACK_OFFSETS = (SHA3_STACK_OFFSETS @
    [WORD_RULE `word_sub (word_add lo (word 336)) (word 320):int32 = word_add lo (word 16)`;
     WORD_RULE `word_sub (word_add lo (word 336)) (word 288):int32 = word_add lo (word 48)`]);;

let RV32_SHAKE256_SINGLEBLOCK_BODY_TAC outlen safe traced absorb permute extract clear =
  let args xs = if traced then `read events s`::xs else xs in
  let ghost xs = if safe then [] else xs in
  let len = if safe then `inlen:num` else `LENGTH(inp:byte list)` in
  let imports = [`pc:num`;`addr_memcpy:num`;`val(mf:int32)`;`addr_randombytes:num`] in
  let call th xs = KECCAK_IMAGE_CALL_TAC RV32_SHAKE256_EXEC th (args xs) in
  let step = RV32_IMAGE_STEPS_TAC RV32_SHAKE256_EXEC in
  let jump = RV32_JALR_STEP_TAC RV32_SHAKE256_EXEC in
  RV32_SHAKE256_SINGLEBLOCK_INIT_TAC safe THEN
  call absorb ([`read SP s`;`136`;`m:int32`;len;`31`] @ ghost [`num_of_bytelist inp`] @
       [`pc:num`;`addr_memcpy:num`;`addr_randombytes:num`;`read SP s`;`read RA s`]) 16 THEN
  step [17;18;19] THEN jump `word(pc+mlkem_keccakf1600_permute):int32` 20 THEN
  call permute ([`read SP s`] @ ghost [RV32_SHAKE256_STATE] @ imports @ [`read SP s`;`read RA s`]) 21 THEN
  step (22--29) THEN jump `word(pc+mlkem_keccakf1600_extract_bytes):int32` 30 THEN
  call extract ([`read SP s`;`out:int32`;`0`;mk_small_numeral outlen] @ ghost [mk_comb(`keccak_f1600`,RV32_SHAKE256_STATE)] @
       imports @ [`read RA s`]) 31 THEN
  step (32--39) THEN jump `word(pc+plt_memset):int32` 40 THEN
  (SHA3_GOT_TAC `s40:riscvstate` THEN
  MP_TAC(SPECL ((if traced then [`read events s40`] else []) @
       [`pc:num`;`read SP s40`;`word 0:int32`;`word 224:int32`;`read RA s40`]) clear) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
    ASM_REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN CONV_TAC (LAND_CONV WORD_REDUCE_CONV) THEN
    RISCV_BIGSTEP_TAC RV32_SHAKE256_EXEC "s41" THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC]]) THEN
  step (42--49) THEN RULE_ASSUM_TAC(REWRITE_RULE RV32_SHAKE256_STACK_OFFSETS) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let RV32_SHAKE256_SINGLEBLOCK_DIGEST_TAC =
  REWRITE_TAC[shake256; keccak_absorb_once_state; LET_DEF;LET_END_DEF;MULT_CLAUSES;EXP;DIV_1] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC KECCAK_SPONGE_BYTES THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;;

let RV32_SHAKE256_SINGLEBLOCK_CORRECT_TAC outlen =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SHA3_EXTERNAL_THEN MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
   (fun ab -> SHA3_EXTERNAL_THEN MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
    (RV32_SHAKE256_SINGLEBLOCK_BODY_TAC outlen false false ab MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
      MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT)) THEN RV32_SHAKE256_SINGLEBLOCK_DIGEST_TAC;;

let RV32_SHAKE256_SINGLEBLOCK_TRACED_TAC outlen safe absorb permute extract clear =
  SHA3_TRACE_INIT_TAC (RV32_SHAKE256_SINGLEBLOCK_TRACE outlen) absorb permute extract clear THEN
  USE_THEN "fabsorb" (fun ab -> USE_THEN "fperm" (fun pm -> USE_THEN "fextract" (fun ex ->
   USE_THEN "fclear" (RV32_SHAKE256_SINGLEBLOCK_BODY_TAC outlen safe true ab pm ex)))) THEN
  (if safe then ALL_TAC else CONJ_TAC THENL [RV32_SHAKE256_SINGLEBLOCK_DIGEST_TAC;ALL_TAC]) THEN
  W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
  REWRITE_TAC(RV32_SHAKE256_STACK_OFFSETS @ [ITLIST;APPEND;APPEND_NIL;GSYM APPEND_ASSOC]) THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC;;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,RV32_SHAKE256_SINGLEBLOCK_CORRECT_TAC 32);;
let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_SHAKE256_SINGLEBLOCK_TRACED_TAC 32 true MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE);;

let MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_SHAKE256_32_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_SHAKE256_SINGLEBLOCK_TRACED_TAC 32 false MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL);;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,RV32_SHAKE256_SINGLEBLOCK_CORRECT_TAC 128);;
let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_SHAKE256_SINGLEBLOCK_TRACED_TAC 128 true MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
   MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE);;

let MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_SHAKE256_128_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_SHAKE256_SINGLEBLOCK_TRACED_TAC 128 false MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL
   MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL);;
