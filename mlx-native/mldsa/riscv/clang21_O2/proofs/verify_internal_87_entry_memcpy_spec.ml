(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_entry_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

let MLDSA_VERIFY_INTERNAL_87_ENTRY_AFTER_MEMCPY_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc incoming ra sg m ml pre pl pk ext.
    aligned 4096 (word pc:int32) /\ aligned 4 mc /\ aligned 16 incoming /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub incoming (word 0x10e00),0x10e00))
      [word pc,libmldsa_size;sg,4627;ea,el]
    ==> ?delta. !e ctilde packed mf mr r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
           read PC s = word(pc + mldsa87_verify_internal) /\ read SP s = incoming /\
           read RA s = ra /\ C_ARGUMENTS [sg;m;ml;pre;pl;pk;ext] s /\
           read S0 s = r0 /\ read S1 s = r1 /\
           read S2 s = r2 /\ read S3 s = r3 /\
           read S4 s = r4 /\ read S5 s = r5 /\
           read S6 s = r6 /\ read S7 s = r7 /\
           read S8 s = r8 /\ read S9 s = r9 /\
           read (memory :> bytes(sg,64)) s = ctilde /\
           (!j. j<4480 ==>
             read (memory :> bytes8
               (word_add (word_add sg (word 64)) (word j))) s = packed j) /\
           read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let sp = mldsa_verify87_local_sp incoming in
           ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
           read PC s = word(pc+0x13e74) /\ read SP s = sp /\
           aligned 16 (word_add sp (word 16)) /\
           read S0 s = incoming /\ read S1 s = r1 /\ read S2 s = pk /\
           read S3 s = sg /\ read S4 s = m /\ read S5 s = ml /\
           read S6 s = pl /\ read S7 s = pre /\
           read S8 s = ext /\ read S9 s = r9 /\
           read (memory :> bytes32(word_sub incoming (word 4))) s = ra /\
           read (memory :> bytes32(word_sub incoming (word 8))) s = r0 /\
           read (memory :> bytes32(word_sub incoming (word 12))) s = r1 /\
           read (memory :> bytes32(word_sub incoming (word 16))) s = r2 /\
           read (memory :> bytes32(word_sub incoming (word 20))) s = r3 /\
           read (memory :> bytes32(word_sub incoming (word 24))) s = r4 /\
           read (memory :> bytes32(word_sub incoming (word 28))) s = r5 /\
           read (memory :> bytes32(word_sub incoming (word 32))) s = r6 /\
           read (memory :> bytes32(word_sub incoming (word 36))) s = r7 /\
           read (memory :> bytes32(word_sub incoming (word 40))) s = r8 /\
           read (memory :> bytes32(word_sub incoming (word 44))) s = r9 /\
           read (memory :> bytes(word_add sp (word 0x10860),64)) s = ctilde /\
           (!j. j<4480 ==>
             read (memory :> bytes8
               (word_add (word_add sg (word 64)) (word j))) s = packed j) /\
           read (memory :> bytes(ea,el)) s = ev /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [sg,64;ea,el;word(pc + got_memcpy),4;
              word_sub incoming (word 0x10e00),0x10e00]
             [word_sub incoming (word 0x10e00),0x10e00])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
       MAYCHANGE [memory :> bytes(word_sub incoming (word 0x10e00),0x10e00)])`;;

let MLDSA_VERIFY_INTERNAL_87_ENTRY_AFTER_MEMCPY = assume_spec MLDSA_VERIFY_INTERNAL_87_ENTRY_AFTER_MEMCPY_STMT;;
