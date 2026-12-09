(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* Both larger verification routines end with the same ABI epilogue.  The
   saved-register area is the 44 bytes below the caller's SP. *)
let mldsa_verify_internal_return exec entry =
  prove
   (vsubst [mk_small_numeral entry,`entry:num`]
    `!pc base ra. aligned 16 base /\ aligned 4 ra ==>
      ?delta. !e status r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
      ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+entry) /\
            read S0 s = word_add base (word 0x7f0) /\
            read S1 s = status /\
            read (memory :> bytes32(word_add base (word 0x7ec))) s = ra /\
            read (memory :> bytes32(word_add base (word 0x7e8))) s = r0 /\
            read (memory :> bytes32(word_add base (word 0x7e4))) s = r1 /\
            read (memory :> bytes32(word_add base (word 0x7e0))) s = r2 /\
            read (memory :> bytes32(word_add base (word 0x7dc))) s = r3 /\
            read (memory :> bytes32(word_add base (word 0x7d8))) s = r4 /\
            read (memory :> bytes32(word_add base (word 0x7d4))) s = r5 /\
            read (memory :> bytes32(word_add base (word 0x7d0))) s = r6 /\
            read (memory :> bytes32(word_add base (word 0x7cc))) s = r7 /\
            read (memory :> bytes32(word_add base (word 0x7c8))) s = r8 /\
            read (memory :> bytes32(word_add base (word 0x7c4))) s = r9 /\
            read events s = e)
       (\s. read PC s = ra /\ C_RETURN s = status /\
            read SP s = word_add base (word 0x7f0) /\
            read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
            read S3 s = r3 /\ read S4 s = r4 /\ read S5 s = r5 /\
            read S6 s = r6 /\ read S7 s = r7 /\ read S8 s = r8 /\
            read S9 s = r9 /\ read events s = APPEND delta e /\
            memaccess_inbounds delta [word_add base (word 0x7c4),44] [])
       (MAYCHANGE [PC;RA;SP;A0;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
        MAYCHANGE [events])`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
   REWRITE_TAC[C_RETURN] THEN ENSURES_INIT_TAC "s0" THEN
   RV32_IMAGE_STEPS_TAC exec (1--15) THEN
   ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[RISCV_JALR_ALIGNED_MASK_WORD] THEN
   CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC; DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_return
    (MLDSA_SIGNING_EXEC "verify_internal_65_return" (0xfa90,0xfacc)) 0xfa90);;

let MLDSA_VERIFY_INTERNAL_87_RETURN  = assuming_proofs (fun () ->
  mldsa_verify_internal_return
    (MLDSA_SIGNING_EXEC "verify_internal_87_return" (0x14398,0x143d4)) 0x14398);;
