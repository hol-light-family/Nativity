(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/shake256_squeeze.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keccak_bytes_spec.ml";;

(* At the SHAKE256 rate boundary, a positive request of at most 136 bytes
   takes one permutation and one extract. *)
let mldsa_shake256_squeeze_partial  = assuming_proofs (fun () ->
  let entry = rv32im_mldsa_multilevel_O2_mldsa_shake256_squeeze_offset in
  let exec = RISCV_IMAGE_EXEC_RULE rv32im_mldsa_multilevel_O2_load1 0x4440
    rv32im_mldsa_multilevel_O2_mldsa_shake256_squeeze_mc
    (entry,entry+rv32im_mldsa_multilevel_O2_mldsa_shake256_squeeze_size) in
  fun len ->
  if len < 1 || len > 136 then invalid_arg "mldsa_shake256_squeeze_partial";
  let n = mk_small_numeral len in
  let extract_step = if len = 136 then 34 else 32 in
  let stmt = vsubst [n,`len:num`;mk_small_numeral (8 * len),`bits:num`]
   `!dst ctx pc sp ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ctx /\ aligned 4 ra /\
    PAIRWISE nonoverlapping [(ctx,204);(dst,len);(word_sub sp (word 320),320);(word pc,libmldsa_size)]
    ==> ?delta. !e (S:1600 word) cp ms rb.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
          read PC s = word(pc + mldsa_shake256_squeeze) /\ read SP s = sp /\ read RA s = ra /\
          C_ARGUMENTS [dst;word len;ctx] s /\ read(memory :> wbytes ctx) s = S /\
          read(memory :> bytes32(word_add ctx (word 200))) s = word 136 /\ read events s = e)
     (\s. read PC s = ra /\ read(memory :> wbytes ctx) s = keccak_f1600 S /\
          read(memory :> bytes32(word_add ctx (word 200))) s = word len /\
          read(memory :> bytes(dst,len)) s = val(keccak_f1600 S) MOD 2 EXP bits /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [ctx,204;dst,len;word_sub sp (word 320),320;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                   [ctx,204;dst,len;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [memory :> bytes(ctx,204);memory :> bytes(dst,len);memory :> bytes(word_sub sp (word 320),320)])` in
  prove (stmt,
  let witness n th = X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) (LABEL_TAC n) th in
  witness "perm" MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  witness "extract" MLDSA_NATIVE_KECCAKF1600_EXTRACT_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  MAP_EVERY X_GEN_TAC [`dst:int32`;`ctx:int32`;`pc:num`] THEN WORD_FORALL_OFFSET_TAC 320 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`ra:int32`] THEN
  let stack = [WORD_RULE `word_sub (word_add base (word 320)) (word 320):int32 = base`;
               WORD_RULE `word_sub (word_add base (word 288)) (word 288):int32 = base`] in
  REWRITE_TAC(stack @ [PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;KECCAK_READ_STATE;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`;`S6`] THEN
  RV32_IMAGE_STEPS_TAC exec (1--20) THEN RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_permute):int32` 21 THEN
  MLDSA_SPONGE_CALL_TAC ~simps:(KECCAK_READ_STATE::stack) exec "perm"
    [`read events s`;`ctx:int32`;`S:1600 word`;`pc:num`;`cp:num`;`ms:num`;`rb:num`;
     `word_add base (word 288):int32`;`read RA s`] 22 THEN
  RV32_IMAGE_STEPS_TAC exec (23--(extract_step-1)) THEN
  RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_extract_bytes):int32` extract_step THEN
  MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE;MULT_CLAUSES;ADD_CLAUSES;WORD_ADD_0;EXP;DIV_1] exec "extract"
    [`read events s`;`ctx:int32`;`dst:int32`;`0`;n;`keccak_f1600 S`;
     `pc:num`;`read RA s`;`cp:num`;`ms:num`;`rb:num`] (extract_step+1) THEN
  RV32_IMAGE_STEPS_TAC exec ((extract_step+2)--(extract_step+16)) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]));;

let MLDSA_VERIFY_SHAKE256_SQUEEZE32 = mldsa_shake256_squeeze_partial 32;;

let MLDSA_SHAKE256_SQUEEZE64 = mldsa_shake256_squeeze_partial 64;;

let MLDSA_SHAKE256_SQUEEZE136 = mldsa_shake256_squeeze_partial 136;;
