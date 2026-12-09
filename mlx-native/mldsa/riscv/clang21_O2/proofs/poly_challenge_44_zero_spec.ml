(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/poly_challenge_44_first_block_spec.ml";;

let MLDSA44_CHALLENGE_ZERO_POLY_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp poly (mc:int32) (rb:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 4 mf /\ aligned 16 sp /\
    ALL (nonoverlapping (poly,1024)) [word pc,libmldsa_size;ea,el]
    ==> ?delta. !e lo hi.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val rb)) /\
          read PC s = word(pc+0x8a28) /\ read SP s = sp /\ read S1 s = poly /\
          read(memory :> bytes32(word_add sp (word 224))) s = lo /\
          read(memory :> bytes32(word_add sp (word 228))) s = hi /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0x8a68) /\ read A0 s = word 8 /\
          read S6 s = word 217 /\ read S7 s = word 1 /\ read S8 s = word 256 /\
          read S5 s = lo /\ read S4 s = hi /\
          read(memory :> bytes(poly,1024)) s = 0 /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sp (word 224),8;poly,1024;word(pc + got_memset),4;ea,el]
                                   [poly,1024])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6;S7;S8] ,,
      MAYCHANGE [memory :> bytes(poly,1024)])`;;

let MLDSA44_CHALLENGE_ZERO_POLY = assume_spec MLDSA44_CHALLENGE_ZERO_POLY_STMT;;
