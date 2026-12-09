(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Each multilevel entry reads rho bytewise, assembles eight little-endian
   words, and stores the first copy at sp. The next three copies use
   memcpy. No source alignment is required by the byte loads. *)
let mldsa_matrix_rho_copy level start =
  let stop=start+88*4 in
  let exec=MLDSA_SIGNING_EXEC ("mldsa" ^ string_of_int level ^ "_matrix_rho_copy") (start,stop) in
  let at=vsubst[mk_small_numeral start,`entry:num`; mk_small_numeral stop,`exit:num`] in
  prove(at `!pc sp src. aligned 4 (word pc:int32) /\ aligned 4 sp /\ nonoverlapping (sp,32) (word pc,libmldsa_size)
     ==> ?delta. !e rho. ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s=word(pc+entry) /\ read SP s=sp /\ read A1 s=src /\ read S2 s=src /\
            read(memory :> bytes256 src) s=rho /\ read events s=e)
       (\s. read PC s=word(pc+exit) /\ read(memory :> bytes256 sp) s=rho /\
            read events s=APPEND delta e /\ memaccess_inbounds delta [src,32] [sp,32])
       (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2;T3;T4;T5;T6;S3;S4;S5;S6;S7] ,,
        MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(sp,32)])`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o CONV_RULE(READ_MEMORY_SPLIT_CONV 5) o
      check(fun th->concl th=`read(memory :> bytes256 src) s0=rho`)) THEN
    RV32_IMAGE_STEPS_TAC exec (1--88) THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC(READ_MEMORY_SPLIT_CONV 3) THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN POP_ASSUM_LIST(K ALL_TAC) THEN BITBLAST_TAC;
      CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]]);;

let MLDSA44_MATRIX_RHO_COPY  = assuming_proofs (fun () ->
  mldsa_matrix_rho_copy 44 0x9380);;

let MLDSA65_MATRIX_RHO_COPY  = assuming_proofs (fun () ->
  mldsa_matrix_rho_copy 65 0xdc3c);;

let MLDSA87_MATRIX_RHO_COPY  = assuming_proofs (fun () ->
  mldsa_matrix_rho_copy 87 0x1249c);;
