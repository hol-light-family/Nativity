(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvecl_chknorm_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

(* The vector occupies 4096 bytes at SP+0x4c20. Only the final branch
   depends on its norm. The call itself has a data-independent trace. *)
let MLDSA_VERIFY_INTERNAL_44_NORM_GATE_STMT =
 `?trace. !e pc sp z x mc mf mr.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ word_add sp (word 0x4c20) = z /\
    ALL (nonoverlapping (word_sub sp (word 16),16)) [(z,4096);(word pc,libmldsa_size)]
    ==> ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mldsa_multilevel_O2_image pc mc mf mr) /\
          read PC s = word(pc+0xb194) /\ read SP s = sp /\
          (!i. i<1024 ==> read(memory :> bytes32(word_add z (word(4*i)))) s = x i) /\
          read events s = e)
     (\s. let bad = ~(mld_polyvec_chknorm 4 x (word 130994) = word 0) in
          read PC s = word(if bad then pc+0xb55c else pc+0xb1b8) /\
          read S3 s = word 0xfffffffa /\
          read events s = APPEND (trace pc sp z bad) e /\
          memaccess_inbounds (trace pc sp z bad)
            [z,4096;word_sub sp (word 16),16] [word_sub sp (word 16),16])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3] ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word 16),16)])`;;

let MLDSA_VERIFY_INTERNAL_44_NORM_GATE = assume_spec MLDSA_VERIFY_INTERNAL_44_NORM_GATE_STMT;;
