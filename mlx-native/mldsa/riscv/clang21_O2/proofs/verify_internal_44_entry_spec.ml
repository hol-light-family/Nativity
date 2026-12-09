(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

let mldsa_verify44_local_sp = new_definition
 `mldsa_verify44_local_sp (sp:int32) =
     word_and (word_sub sp (word 0x60c0)) (word 0xffffffe0)`;;

let MLDSA_VERIFY44_WORD_BYTES_STMT =
 `!a s v. read(memory :> bytes32(a:int32)) s = v ==>
    !k. k<4 ==> read(memory :> bytes8(word_add a (word k))) s = word_subword v (8*k,8)`;;

let MLDSA_VERIFY44_WORD_BYTES = assume_spec MLDSA_VERIFY44_WORD_BYTES_STMT;;

let MLDSA_VERIFY_INTERNAL_44_ENTRY_STMT =
 `!pc incoming ra sg m ml pre pl pk ext.
    aligned 4096 (word pc:int32) /\ aligned 16 incoming /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub incoming (word 0x60d0),0x60d0))
      [word pc,libmldsa_size;sg,32]
    ==> ?delta. !e c mc mf mr r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
           read PC s = word(pc + mldsa44_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sg;m;ml;pre;pl;pk;ext] s /\
           read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
           read S3 s = r3 /\ read S4 s = r4 /\ read S5 s = r5 /\
           read S6 s = r6 /\ read S7 s = r7 /\ read S8 s = r8 /\
           read S9 s = r9 /\ read S10 s = r10 /\ read S11 s = r11 /\
           (!i. i<32 ==> read(memory :> bytes8(word_add sg (word i))) s = c i) /\ read events s = e)
      (\s. let sp = mldsa_verify44_local_sp incoming in
           read PC s = word(pc+0xb17c) /\ read SP s = sp /\ read S0 s = incoming /\
           read S2 s = sg /\ read S4 s = m /\ read S5 s = ml /\
           read S7 s = pre /\ read S6 s = pl /\ read S1 s = pk /\ read S8 s = ext /\
           read S9 s = word_add sp (word 0x5c3c) /\
           read(memory :> bytes32(word_sub incoming (word 4))) s = ra /\
           read(memory :> bytes32(word_sub incoming (word 8))) s = r0 /\
           read(memory :> bytes32(word_sub incoming (word 12))) s = r1 /\
           read(memory :> bytes32(word_sub incoming (word 16))) s = r2 /\
           read(memory :> bytes32(word_sub incoming (word 20))) s = r3 /\
           read(memory :> bytes32(word_sub incoming (word 24))) s = r4 /\
           read(memory :> bytes32(word_sub incoming (word 28))) s = r5 /\
           read(memory :> bytes32(word_sub incoming (word 32))) s = r6 /\
           read(memory :> bytes32(word_sub incoming (word 36))) s = r7 /\
           read(memory :> bytes32(word_sub incoming (word 40))) s = r8 /\
           read(memory :> bytes32(word_sub incoming (word 44))) s = r9 /\
           read(memory :> bytes32(word_sub incoming (word 48))) s = r10 /\
           read(memory :> bytes32(word_sub incoming (word 52))) s = r11 /\
           (!i. i<32 ==> read(memory :> bytes8(word_add sp (word(0x5c40+i)))) s = c i) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [sg,32] [word_sub incoming (word 0x60d0),0x60d0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
       MAYCHANGE [memory :> bytes(word_sub incoming (word 0x60d0),0x60d0)])`;;

let MLDSA_VERIFY_INTERNAL_44_ENTRY = assume_spec MLDSA_VERIFY_INTERNAL_44_ENTRY_STMT;;
