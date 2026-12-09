(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_derand_copy_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

(* Clang copies the unaligned 32-byte suffix after decoding the key. *)
let RV32_ENC_RHO_RULE k =
  let first,rho,base,regs=match k with
   | 2 -> 0x8c6c,8224,`S5`,[`S4`;`S6`;`S8`;`S9`;`S10`;`S11`]
   | 3 -> 0xc058,13088,`S5`,[`S4`;`S6`;`S7`;`S8`;`S9`;`S10`]
   | 4 -> 0x3774,18976,`S7`,[`S4`;`S5`;`S8`;`S9`;`S10`;`S11`]
   | _ -> failwith "Unsupported ML-KEM rank" in
  let num=mk_small_numeral in
  let at=vsubst[num(384*k),`packed:num`;num rho,`rhooff:num`;num(rho+28),`tip:num`;
                num first,`first:num`;num(first+352),`last:num`;base,`reg:(riscvstate,int32)component`;
                mk_list(regs,type_of `PC`),`regs:((riscvstate,int32)component)list`] in
  let src=at `word_add pk (word packed):int32` and dst=at `word_add sp (word rhooff):int32` in
  let trace=list_mk_abs([`pk:int32`;`sp:int32`],enc_copy_trace src dst) in
  let stmt=at(vsubst[trace,`trace:int32->int32->(32 address_uarch_event)list`]
   `!e pk sp (x:int256) pc. aligned 4 sp /\ nonoverlapping (word_add sp (word rhooff),32) (word pc,libmlkem_size)
    ==> ensures riscv
      (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
           read PC s=word(pc+first) /\ read SP s=sp /\ read S4 s=pk /\
           read (reg:(riscvstate,int32)component) s=word_add sp (word tip) /\
           read(memory :> bytes256(word_add pk (word packed))) s=x /\ read events s=e)
      (\s. read PC s=word(pc+last) /\ read(memory :> bytes256(word_add sp (word rhooff))) s=x /\
           read events s=APPEND (trace pk sp) e /\
           memaccess_inbounds (trace pk sp) [word_add pk (word packed),32] [word_add sp (word rhooff),32])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (regs:((riscvstate,int32)component)list) ,,
       MAYCHANGE [memory :> bytes(word_add sp (word rhooff),32)])`) in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(256*k)^"_indcpa_enc") in
  let norm=REWRITE_CONV[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THENC DEPTH_CONV NUM_ADD_CONV in
  prove(stmt, REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(READ_MEMORY_SPLIT_CONV 5 THENC norm) o
       check(fun th->rhs(concl th)=`x:int256`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--88) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3 THENC norm) THEN ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      REWRITE_TAC[APPEND] THEN CONV_TAC norm THEN REFL_TAC;
      DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let RV32_ENC_RHO_K2 = assuming_proofs (fun () -> RV32_ENC_RHO_RULE 2);;
let RV32_ENC_RHO_K3 = assuming_proofs (fun () -> RV32_ENC_RHO_RULE 3);;
let RV32_ENC_RHO_K4 = assuming_proofs (fun () -> RV32_ENC_RHO_RULE 4);;
