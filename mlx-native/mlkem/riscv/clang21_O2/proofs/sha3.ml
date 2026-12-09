(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_extract_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_state.ml";;
needs "lib/riscv/image_exec.ml";;
needs "spec/fips202/properties/keccak_fips202.ml";;

needs "mlkem/riscv/lib/sha3.ml";;

let SHA3_INIT_TAC = SHA3_INIT_WITH_TAC `rv32im_mlkem_multilevel_O2_load1`
  MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;
let SHA3_GOT_TAC = SHA3_GOT_AT_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET;;
let SHA3_CLEAR_TAC = SHA3_CLEAR_AT_TAC SHA3_GOT_TAC `s30:riscvstate` "s31";;

(* The trace of each callee is determined by public arguments. The stack
   pointer used here is the low end of the 544-byte frame. Calls append
   their events to the caller's trace in reverse execution order. *)
let SHA3_TRACE entry rate outlen =
  let sites = [124; 108; 104; 88; 84; 64; 60; 52; 48] in
  let offsets = map (fun n -> mk_small_numeral(entry + n),mk_var("site" ^ string_of_int n,`:num`)) sites in
  vsubst ((rate,`rate:num`)::(outlen,`outlen:num`)::offsets)
 `\(m:int32) (out:int32) (len:num) pc (sp:int32) (ra:int32).
   let st = word_add sp (word 328) in
   APPEND [EventJump(word(pc + site124),ra,T);
           EventLoad(word_add sp (word 532),4); EventLoad(word_add sp (word 536),4);
           EventLoad(word_add sp (word 540),4)]
    (APPEND (fclear pc st (word 0:int32) (word 200:int32) (word(pc + site108):int32))
     (CONS (EventJump(word(pc + site104),word(pc + plt_memset),T))
      (APPEND (fextract st out 0 (outlen:num) pc (word(pc + site88):int32))
       (CONS (EventJump(word(pc + site84),word(pc + mlkem_keccakf1600_extract_bytes),T))
        (APPEND (fperm st pc (word_add sp (word 32)) (word(pc + site64):int32))
         (CONS (EventJump(word(pc + site60),word(pc + mlkem_keccakf1600_permute),T))
          (APPEND (fabsorb st (rate:num) m len 6 pc sp (word(pc + site52):int32))
            [EventJump(word(pc + site48),word(pc + mlk_keccak_absorb_once),T);
             EventStore(word_add sp (word 532),4); EventStore(word_add sp (word 536),4);
             EventStore(word_add sp (word 540),4)])))))))`;;

let SHA3_TRACE_INIT_TAC trace absorb permute extract clear =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SHA3_EXTERNAL_THEN absorb (SHA3_WITH_TRACE "fabsorb") THEN
  SHA3_WITH_TRACE "fperm" permute THEN SHA3_WITH_TRACE "fextract" extract THEN
  SHA3_EXTERNAL_THEN clear (SHA3_WITH_TRACE "fclear") THEN
  EXISTS_TAC trace THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  X_GEN_TAC `e:(32 address_uarch_event)list`;;


let rv32_sha3_proof_tactics symbol mc rate_bytes digest_bytes hash =
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
               mc (layout_range symbol) in
  let rate = mk_small_numeral rate_bytes and outlen = mk_small_numeral digest_bytes in
  let trace = SHA3_TRACE (layout symbol) rate outlen in
  let state = vsubst [rate,`rate:num`]
    `keccak_absorb_once_state rate 6 (LENGTH inp) (num_of_bytelist inp)` in
  let digest = REWRITE_TAC[hash; keccak_absorb_once_state; LET_DEF; LET_END_DEF;
                           MULT_CLAUSES; EXP; DIV_1] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC KECCAK_SPONGE_BYTES THEN REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV in
  let body safe traced absorb permute extract clear =
    let args xs = if traced then `read events s`::xs else xs in
    let ghost xs = if safe then [] else xs in
    let len = if safe then `inlen:num` else `LENGTH(inp:byte list)` in
    let imports = [`pc:num`; `addr_memcpy:num`; `val(mf:int32)`; `addr_randombytes:num`] in
    let call th xs next = KECCAK_IMAGE_CALL_TAC exec th (args xs) next in
    let jump target = RV32_JALR_STEP_TAC exec target in
    MAP_EVERY X_GEN_TAC [`out:int32`; `m:int32`; (if safe then `inlen:num` else `inp:byte list`);
                         `pc:num`; `addr_memcpy:num`; `addr_randombytes:num`] THEN
    WORD_FORALL_OFFSET_TAC 544 THEN MAP_EVERY X_GEN_TAC [`sp:int32`; `ra:int32`] THEN
    SHA3_INIT_TAC THEN RV32_IMAGE_STEPS_TAC exec (1--12) THEN
    jump `word(pc + mlk_keccak_absorb_once):int32` 13 THEN
    call absorb ([`read A0 s`; rate; `m:int32`; len; `6`] @ ghost [`num_of_bytelist inp`] @
                 [`pc:num`; `addr_memcpy:num`; `addr_randombytes:num`; `read SP s`; `read RA s`]) 14 THEN
    RV32_IMAGE_STEPS_TAC exec (15--16) THEN jump `word(pc + mlkem_keccakf1600_permute):int32` 17 THEN
    call permute ([`read A0 s`] @ ghost [state] @ imports @ [`read SP s`; `read RA s`]) 18 THEN
    RV32_IMAGE_STEPS_TAC exec (19--23) THEN jump `word(pc + mlkem_keccakf1600_extract_bytes):int32` 24 THEN
    call extract ([`read A0 s`; `out:int32`; `0`; outlen] @ ghost [mk_comb(`keccak_f1600`,state)] @
                  imports @ [`read RA s`]) 25 THEN
    RV32_IMAGE_STEPS_TAC exec (26--29) THEN jump `word(pc + plt_memset):int32` 30 THEN
    SHA3_CLEAR_TAC exec clear (args [`pc:num`; `read A0 s`; `word 0:int32`; `word 200:int32`; `read RA s`]) THEN
    RV32_IMAGE_STEPS_TAC exec (32--36) THEN RULE_ASSUM_TAC(REWRITE_RULE SHA3_STACK_OFFSETS) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  let correct =
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SHA3_EXTERNAL_THEN MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
      (fun absorb -> SHA3_EXTERNAL_THEN MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
       (body false false absorb MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
         MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT)) THEN digest in
  let traced safe absorb permute extract clear =
    SHA3_TRACE_INIT_TAC trace absorb permute extract clear THEN
    USE_THEN "fabsorb" (fun ab -> USE_THEN "fperm" (fun pm -> USE_THEN "fextract" (fun ex ->
      USE_THEN "fclear" (body safe true ab pm ex)))) THEN
    (if safe then ALL_TAC else CONJ_TAC THENL [digest; ALL_TAC]) THEN
    W(fun (_,w) -> let _,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC in
  correct,
  traced true MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
    MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
    MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
    MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE,
  traced false MLKEM_NATIVE_KECCAK_ABSORB_ONCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLKEM_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL;;
