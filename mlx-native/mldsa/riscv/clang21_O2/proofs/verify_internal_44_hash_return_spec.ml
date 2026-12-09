(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_hash_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_decision_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_squeeze32_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

let MLDSA_VERIFY44_SQUEEZED_BYTES_STMT =
 `!a s n M. read(memory :> bytes(a,32)) s =
       val(keccak_f1600(mld_shake256_state n M)) MOD 2 EXP 256
     ==> !j. j<32 ==> read(memory :> bytes8(word_add a (word j))) s = mld_shake256_byte n M j`;;

let MLDSA_VERIFY44_SQUEEZED_BYTES = assume_spec MLDSA_VERIFY44_SQUEEZED_BYTES_STMT;;

(* Start when all four public-key rows have been processed. The core
   hashes mu || packed_w1, compares the resulting bytes with ctilde,
   clears its workspace, restores the caller's SP and returns. *)
let MLDSA_VERIFY_INTERNAL_44_HASH_AND_RETURN_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp base ra. aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ aligned 16 base /\ aligned 4 ra /\
    ALLPAIRS nonoverlapping
      [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 320),320]
      [word pc,libmldsa_size;ea,el;word_add base (word 0x7bc),52]
    ==> ?delta. !e mu rows c cp rb.
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc (val(cp:int32)) (val mf) (val(rb:int32))) /\
          read PC s = word(pc+0xb414) /\ read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\
          read S9 s = word_add sp (word 0x5c3c) /\
          read(memory :> bytes32(word_add base (word 0x7ec))) s = ra /\
          read(memory :> bytes(word_add sp (word 0x5c60),64)) s = mu /\
          read(memory :> bytes(word_add sp (word 0x5ca0),768)) s = rows /\
          (!i. i<32 ==> read(memory :> bytes8(word_add (word_add sp (word 0x5c40)) (word i))) s = c i) /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read SP s = word_add base (word 0x7f0) /\
          C_RETURN s = (if !i. i<32 ==> c i = mld_shake256_byte 832 (mu+2 EXP 512 * rows) i
                        then word 0 else word 0xfffffffa) /\
          ALL (\(off,n). read(memory :> bytes(word_add sp (word off),n)) s = 0)
            [(32,1024);(1056,1024);(2080,16384);(0x4820,1024);(0x4c20,4096);
             (0x5c60,64);(0x5ca0,768)] /\
          (!i. i<16 ==> read(memory :> bytes32(word_add sp (word(0x5c20+4*i)))) s = word 0) /\
          read(memory :> bytes(word_add sp (word 0x5fb0),208)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
           [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 320),320;
            word_add base (word 0x7bc),52;ea,el;word(pc + got_memset),4;word(pc + rodata_mld_KeccakF_RoundConstants),192]
           [word_add sp (word 32),0x5f80;word_add sp (word 0x5fb0),208;word_sub sp (word 320),320])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 32),0x5f80);
                 memory :> bytes(word_add sp (word 0x5fb0),208);memory :> bytes(word_sub sp (word 320),320)])`;;

let MLDSA_VERIFY_INTERNAL_44_HASH_AND_RETURN = assume_spec MLDSA_VERIFY_INTERNAL_44_HASH_AND_RETURN_STMT;;
