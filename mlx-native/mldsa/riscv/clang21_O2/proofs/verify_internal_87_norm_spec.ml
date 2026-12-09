(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_chknorm_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_VERIFY_INTERNAL_87_NORM_EXEC =
  MLDSA_SIGNING_EXEC "verify_internal_87_norm" (0x13e8c,0x13eb0);;

(* The vector occupies 7168 bytes at SP+0xec20. Only the final branch
   depends on its norm. The call itself has a data-independent trace. *)
let MLDSA_VERIFY_INTERNAL_87_NORM_GATE_STMT =
 `?trace. !e pc sp z x mc mf mr.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ word_add sp (word 0xec20) = z /\
    ALL (nonoverlapping (word_sub sp (word 32),32)) [(z,7168);(word pc,libmldsa_size)]
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+0x13e8c) /\ read SP s = sp /\
          (!i. i<1792 ==> read(memory :> bytes32(word_add z (word(4*i)))) s = x i) /\
          read events s = e)
     (\s. let bad = ~(mld_polyvec_chknorm 7 x (word 524168) = word 0) in
          read PC s = word(if bad then pc+0x14254 else pc+0x13eb0) /\
          read S1 s = word 0xfffffffa /\
          read events s = APPEND (trace pc sp z bad) e /\
          memaccess_inbounds (trace pc sp z bad)
            [z,7168;word_sub sp (word 32),32] [word_sub sp (word 32),32])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 32),32)])`;;

let MLDSA_VERIFY_INTERNAL_87_NORM_GATE = assume_spec MLDSA_VERIFY_INTERNAL_87_NORM_GATE_STMT;;
