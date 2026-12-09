(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* The nonzero selector makes the verifier copy 64 bytes at the message
   pointer. There is no test of mlen or read from the prefix on this path. *)
let MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc sp m. aligned 4096 (word pc:int32) /\ aligned 4 mc /\ aligned 16 sp /\
    ALL (nonoverlapping (word_add sp (word 0x5c60),64)) [(m,64);(ea,el);(word pc,libmldsa_size)]
    ==> ?delta. !e ext mu mf mr.
    ~(ext = word 0) ==>
    ensures riscv
     (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
          read PC s = word(pc+0xb1b8) /\ read SP s = sp /\ read S4 s = m /\ read S8 s = ext /\
          read(memory :> bytes(m,64)) s = mu /\
          read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb2c4) /\ read(memory :> bytes(word_add sp (word 0x5c60),64)) s = mu /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [m,64;word_add sp (word 0x5c60),64;ea,el;word(pc + got_memcpy),4]
                                   [word_add sp (word 0x5c60),64])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_add sp (word 0x5c60),64)])`;;

let MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU = assume_spec MLDSA_VERIFY_INTERNAL_44_EXTERNAL_MU_STMT;;
