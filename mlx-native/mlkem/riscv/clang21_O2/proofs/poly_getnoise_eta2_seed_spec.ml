(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

let RV32_NOISE_ETA2_SEED_RULE symbol =
  let entry = layout symbol and exec = MLKEM_RANDOM_WRAPPER_EXEC symbol in
  let at = vsubst[mk_small_numeral(entry+56),`start:num`;mk_small_numeral(entry+0x19c),`next:num`] in
  prove(at `?f. !e sp seed m nonce pc.
    aligned 4 sp /\ nonoverlapping (sp,33) (word pc,libmlkem_size)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
           read PC s = word(pc+start) /\ read SP s = sp /\ read A1 s = seed /\ read A2 s = nonce /\
           read(memory :> bytes256 seed) s = m /\ read events s = e)
      (\s. read PC s = word(pc+next) /\ read(memory :> bytes256 sp) s = m /\
           read(memory :> bytes8(word_add sp (word 32))) s = word_zx nonce /\
           (?es. read events s = APPEND es e /\ es = f seed sp /\ memaccess_inbounds es [seed,32] [sp,33]))
      (MAYCHANGE [PC;T0;T1;T2;T3;T4;T5;T6;A0;A1;A3;A4;A5;A6;A7;S2;S3;S4;S5;S6;S7;S8] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,33)])`,
    W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(READ_MEMORY_SPLIT_CONV 5) o
                check(fun th -> concl th = `read(memory :> bytes256 seed) s0 = m`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--89) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      W(fun (_,w) -> let _,b = dest_exists w in
        EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND] THEN CONJ_TAC THENL [UNIFY_REFL_TAC;DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]]);;

let MLKEM512_NOISE_ETA2_SEED = assuming_proofs (fun () -> RV32_NOISE_ETA2_SEED_RULE "mlkem512_poly_getnoise_eta2");;
let MLKEM1024_NOISE_ETA2_SEED = assuming_proofs (fun () -> RV32_NOISE_ETA2_SEED_RULE "mlkem1024_poly_getnoise_eta2");;
