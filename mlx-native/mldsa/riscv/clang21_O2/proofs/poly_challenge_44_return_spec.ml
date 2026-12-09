(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_refill_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_context_spec.ml";;

let MLDSA44_CHALLENGE_RETURN_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp incoming ra (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
    aligned 4 mf /\ aligned 16 sp /\ aligned 16 incoming /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub sp (word 16),392))
        [word_sub incoming (word 40),40;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e saved.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0x8ac8) /\ read SP s = sp /\ read S0 s = incoming /\
          read(memory :> bytes32(word_sub incoming (word 4))) s = ra /\
          (!i. i<9 ==> read(memory :> bytes32(word_sub incoming (word(8+4*i)))) s = saved i) /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = ra /\ read SP s = incoming /\
          read S0 s = saved 0 /\ read S1 s = saved 1 /\ read S2 s = saved 2 /\
          read S3 s = saved 3 /\ read S4 s = saved 4 /\ read S5 s = saved 5 /\
          read S6 s = saved 6 /\ read S7 s = saved 7 /\ read S8 s = saved 8 /\
          read(memory :> bytes(word_add sp (word 16),208)) s = 0 /\
          read(memory :> bytes(word_add sp (word 224),136)) s = 0 /\
          read(memory :> bytes32(word_add sp (word 368))) s = word 0 /\
          read(memory :> bytes32(word_add sp (word 372))) s = word 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta
            [word_sub sp (word 16),16;word_add sp (word 16),208;word_add sp (word 224),136;
             word_add sp (word 368),4;word_add sp (word 372),4;word_sub incoming (word 40),40;
             word(pc + got_memset),4;ea,el]
            [word_sub sp (word 16),16;word_add sp (word 16),208;word_add sp (word 224),136;
             word_add sp (word 368),4;word_add sp (word 372),4])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);memory :> bytes(word_add sp (word 16),208);
                 memory :> bytes(word_add sp (word 224),136)] ,,
      MAYCHANGE [memory :> bytes32(word_add sp (word 368));memory :> bytes32(word_add sp (word 372))])`;;

let MLDSA44_CHALLENGE_RETURN = assume_spec MLDSA44_CHALLENGE_RETURN_STMT;;
