(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_compare_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_wipe_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_return_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

(* Enter on return from the last SHAKE256 squeeze. The two byte arrays
   are snapshots at that point. Their equality determines the caller's
   result, while the complete trace is independent of both contents. *)
let MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp base ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ aligned 16 base /\ aligned 4 ra /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 16),16]
      [word pc,libmldsa_size;ea,el;word_add base (word 0x7bc),52]
    ==> ?delta. !e x y r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 mc mr.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val mf) (val(mr:int32))) /\
          read PC s = word(pc+0xb4c0) /\ read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\
          read S1 s = word_add sp (word 0x5c20) /\ read S9 s = word_add sp (word 0x5c3c) /\
          (!i. i<32 ==> read(memory :> bytes8(word_add (word_add sp (word 0x5c40)) (word i))) s = x i) /\
          (!i. i<32 ==> read(memory :> bytes8(word_add (word_add sp (word 0x5c20)) (word i))) s = y i) /\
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
          read (memory :> bytes32(word_add base (word 0x7c0))) s = r10 /\
          read (memory :> bytes32(word_add base (word 0x7bc))) s = r11 /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ C_RETURN s = (if !i. i<32 ==> x i = y i then word 0 else word 0xfffffffa) /\
          read SP s = word_add base (word 0x7f0) /\
          read S0 s = r0 /\
          read S1 s = r1 /\
          read S2 s = r2 /\
          read S3 s = r3 /\
          read S4 s = r4 /\
          read S5 s = r5 /\
          read S6 s = r6 /\
          read S7 s = r7 /\
          read S8 s = r8 /\
          read S9 s = r9 /\
          read S10 s = r10 /\
          read S11 s = r11 /\
          ALL (\(off,n). read(memory :> bytes(word_add sp (word off),n)) s = 0)
            [(32,1024);(1056,1024);(2080,16384);(0x4820,1024);(0x4c20,4096);
             (0x5c60,64);(0x5ca0,768)] /\
          (!i. i<16 ==> read(memory :> bytes32(word_add sp (word(0x5c20+4*i)))) s = word 0) /\
          read(memory :> bytes(word_add sp (word 0x5fb0),208)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 16),16;
             word_add base (word 0x7bc),52;ea,el;word(pc + got_memset),4]
            [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 16),16])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 32),0x5f80);
                 memory :> bytes(word_add sp (word 0x5fb0),208);memory :> bytes(word_sub sp (word 16),16)])`;;

let MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN = assume_spec MLDSA_VERIFY_INTERNAL_44_POST_SQUEEZE_RETURN_STMT;;
