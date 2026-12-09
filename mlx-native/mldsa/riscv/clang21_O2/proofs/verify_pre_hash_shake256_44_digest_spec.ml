(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/calls.ml";;

(* The verifier's prologue saves RA and S0--S4, aligns its local SP to 32
   bytes, and prepares the SHAKE256 arguments. Stop at the callee entry. *)
let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_EXEC =
  MLDSA_SIGNING_EXEC "verify_pre_hash_shake256_44_digest_prologue"
    (layout "mldsa44_verify_pre_hash_shake256",0xbb1c);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_STMT =
 `!pc sp ra sig ctx ctxlen msg mlen pk (mc:int32) (mf:int32) (mr:int32).
      aligned 4096 (word pc:int32) /\
      pc + 94028 <= 2 EXP 32 /\
      aligned 16 sp /\
      nonoverlapping (word_sub sp (word 448),448) (word pc,libmldsa_size)
      ==> !e:(32 address_uarch_event)list old_s0:int32 old_s1:int32
             old_s2:int32 old_s3:int32 old_s4:int32.
        ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc + mldsa44_verify_pre_hash_shake256) /\ read SP s = sp /\ read RA s = ra /\
               C_ARGUMENTS [sig;msg;word mlen;ctx;word ctxlen;pk] s /\
               read S0 s = old_s0 /\ read S1 s = old_s1 /\
               read S2 s = old_s2 /\ read S3 s = old_s3 /\ read S4 s = old_s4 /\
               read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                 (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc + mldsa_shake256) /\
               read SP s = word_and (word_sub sp (word 448)) (word 0xffffffe0) /\
               read RA s = word(pc+0xbb1c) /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               read A0 s = word_and (word_sub sp (word 448)) (word 0xffffffe0) /\
               read A1 s = word 64 /\ read A2 s = msg /\ read A3 s = word mlen /\
               read (memory :> bytes32(word_sub sp (word 4))) s = ra /\
               read (memory :> bytes32(word_sub sp (word 8))) s = old_s0 /\
               read (memory :> bytes32(word_sub sp (word 12))) s = old_s1 /\
               read (memory :> bytes32(word_sub sp (word 16))) s = old_s2 /\
               read (memory :> bytes32(word_sub sp (word 20))) s = old_s3 /\
               read (memory :> bytes32(word_sub sp (word 24))) s = old_s4 /\
               read events s = APPEND
                 [EventJump(word(pc+0xbb18),word(pc + mldsa_shake256),T);
                  EventStore(word_sub sp (word 24),4);
                  EventStore(word_sub sp (word 20),4);
                  EventStore(word_sub sp (word 16),4);
                  EventStore(word_sub sp (word 12),4);
                  EventStore(word_sub sp (word 8),4);
                  EventStore(word_sub sp (word 4),4)] e)
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4] ,,
           MAYCHANGE [memory :> bytes(word_sub sp (word 448),448)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_PROLOGUE_STMT;;
