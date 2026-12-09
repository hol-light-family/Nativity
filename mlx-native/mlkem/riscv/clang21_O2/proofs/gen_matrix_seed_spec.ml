(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_copy_spec.ml";;

(* Both generators copy the first lane in-line. The unaligned source is
   read as 32 bytes before eight aligned word stores to the local frame. *)
let RV32_GEN_MATRIX_SEED_RULE k =
  let symbol = "mlkem"^string_of_int(256*k)^"_gen_matrix" in
  let entry = layout symbol in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let trace = enc_copy_trace `seed:int32` `sp:int32` in
  let stmt = vsubst[mk_small_numeral(entry+0x40),`first:num`;
                    mk_small_numeral(entry+0x1a0),`last:num`;
                    list_mk_abs([`seed:int32`;`sp:int32`],trace),`es:int32->int32->(32 address_uarch_event)list`]
   `!e sp seed m pc. aligned 4 sp /\ nonoverlapping (sp,32) (word pc,libmlkem_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s=word(pc+first) /\ read SP s=sp /\ read A1 s=seed /\ read S3 s=seed /\
            read(memory :> bytes256 seed) s=m /\ read events s=e)
       (\s. read PC s=word(pc+last) /\ read(memory :> bytes256 sp) s=m /\
            read events s=APPEND (es seed sp) e /\ memaccess_inbounds (es seed sp) [seed,32] [sp,32])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6;S7;S8] ,,
        MAYCHANGE [memory :> bytes(sp,32)])` in
  prove(stmt, REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(READ_MEMORY_SPLIT_CONV 5) o
      check(fun th -> concl th = `read(memory :> bytes256 seed) s0=m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--88) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_GEN_MATRIX_SEED_K3 = assuming_proofs (fun () -> RV32_GEN_MATRIX_SEED_RULE 3);;
let RV32_GEN_MATRIX_SEED_K4 = assuming_proofs (fun () -> RV32_GEN_MATRIX_SEED_RULE 4);;
