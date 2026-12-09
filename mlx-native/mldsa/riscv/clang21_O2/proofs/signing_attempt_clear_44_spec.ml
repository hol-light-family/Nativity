(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_clear_44_spec.ml";;

let MLDSA_SIGN44_ATTEMPT_CLEAR_EXEC =
  MLDSA_SIGNING_EXEC "signature_44_attempt_clear" (0xa918,0xaa1c);;

(* Six imported memset calls and eight word stores zero the 15136
   consecutive bytes from work+0x7120 through work+0xac3f. S8 points
   at the last word. The cleanup is common to every attempt outcome. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CLEAR_ATTEMPT_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc work. aligned 4 (word pc:int32) /\ aligned 4 mf /\ aligned 16 work /\
      ALL (nonoverlapping (word_add work (word 0x7120),15136)) [word pc,libmldsa_size;ea,el]
      ==> ?delta. !e index status.
        ensures riscv
         (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
              read PC s = word(pc+0xa918) /\ read SP s = work /\
              read S8 s = word_add work (word 0xac3c) /\ read S5 s = index /\
              read S2 s = word 0x3ffd /\ read S10 s = status /\
              read (memory :> bytes(ea,el)) s = ev /\
              read (memory :> bytes32(word(pc + got_memset))) s = mf /\ read events s = e)
         (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
              read PC s = word(pc+0xaa1c) /\ read SP s = work /\ read S5 s = index /\
              read S2 s = word 0x3ffd /\ read S10 s = status /\
              read (memory :> bytes(word_add work (word 0x7120),1024)) s = 0 /\
              read (memory :> bytes(word_add work (word 0x7520),1024)) s = 0 /\
              read (memory :> bytes(word_add work (word 0x7920),4096)) s = 0 /\
              read (memory :> bytes(word_add work (word 0x8920),768)) s = 0 /\
              read (memory :> bytes(word_add work (word 0x8c20),4096)) s = 0 /\
              read (memory :> bytes(word_add work (word 0x9c20),4096)) s = 0 /\
              ALL (\i. read (memory :> bytes32(word_add work (word i))) s = word 0)
                  [0xac20;0xac24;0xac28;0xac2c;0xac30;0xac34;0xac38;0xac3c] /\
              read events s = APPEND delta e /\
              memaccess_inbounds delta [word_add work (word 0x7120),15136;ea,el;word(pc + got_memset),4]
                                       [word_add work (word 0x7120),15136])
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(word_add work (word 0x7120),15136)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CLEAR_ATTEMPT = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CLEAR_ATTEMPT_STMT;;
