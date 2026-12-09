(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* The four-way functions all inline the first 32-byte seed copy and
   load nonce 3 from the ninth argument slot. The remaining three copies
   call memcpy. This range ends before the first memcpy setup. *)
let RV32_NOISE4_SEED_RULE symbol =
  let entry = layout symbol in
  let at = vsubst[mk_small_numeral(entry+0x60),`first:num`;
                  mk_small_numeral(entry+0x1c4),`next:num`] in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  prove(at `?f. !e (sp:int32) top seed m nonce pc.
    aligned 4 sp /\ aligned 4 top /\
    ALL (nonoverlapping (word_add sp (word 32),32)) [word pc,libmlkem_size; top,4]
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+first) /\ read SP s = sp /\ read S0 s = top /\
            read A4 s = seed /\ read S8 s = seed /\
            read(memory :> bytes256 seed) s = m /\ read(memory :> bytes32 top) s = nonce /\
            read events s = e)
       (\s. read PC s = word(pc+next) /\ read S1 s = nonce /\
            read(memory :> bytes256(word_add sp (word 32))) s = m /\
            (?es. read events s = APPEND es e /\ es = f seed sp top /\
                  memaccess_inbounds es [seed,32;top,4] [word_add sp (word 32),32]))
       (MAYCHANGE [PC;RA;T0;T1;T2;T3;T4;T5;T6;A0;A1;A2;A3;A4;A5;A6;A7;S1;S9;S10;S11] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(word_add sp (word 32),32)])`,
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE (READ_MEMORY_SPLIT_CONV 5) o
                 check (fun th -> concl th = `read(memory :> bytes256 seed) s0 = m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--89) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      W(fun (_,w) -> let _,b = dest_exists w in
        EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND] THEN CONJ_TAC THENL [UNIFY_REFL_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]]);;

let MLKEM512_NOISE4_SEED = assuming_proofs (fun () -> RV32_NOISE4_SEED_RULE "mlkem512_poly_getnoise_eta1_4x");;
let MLKEM768_NOISE4_SEED = assuming_proofs (fun () -> RV32_NOISE4_SEED_RULE "mlkem768_poly_getnoise_eta1_4x");;
let MLKEM1024_NOISE4_SEED = assuming_proofs (fun () -> RV32_NOISE4_SEED_RULE "mlkem1024_poly_getnoise_eta1_4x");;
let MLKEM512_NOISE1122_SEED = assuming_proofs (fun () -> RV32_NOISE4_SEED_RULE "mlkem512_poly_getnoise_eta1122_4x");;
