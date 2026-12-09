(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/calls.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_errors.ml";;

(* The vector sampler receives the starting nonce (4*n modulo 65536)
   for the four polynomials of attempt n. The loop bound rules out wrap. *)
let MLDSA44_SIGN_NONCE_WORD_STMT =
 `!n. n < mld_max_signing_attempts 4
       ==> word_ushr (word_shl (word n:int32) 18) 16 = word(4*n)`;;

let MLDSA44_SIGN_NONCE_WORD = assume_spec MLDSA44_SIGN_NONCE_WORD_STMT;;

let MLDSA44_SIGN_INDEX_WORD_STMT =
 `!n. n < mld_max_signing_attempts 4
       ==> word_ushr (word_shl (word n:int32) 16) 16 = word n`;;

let MLDSA44_SIGN_INDEX_WORD = assume_spec MLDSA44_SIGN_INDEX_WORD_STMT;;

let MLDSA44_SIGN_NONCE_EXEC = MLDSA_SIGNING_EXEC "signature_44_nonce" (0xa238,0xa258);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NONCE_CALL_STMT =
 `!n pc e sp seed. aligned 4 (word pc:int32) /\ n < mld_max_signing_attempts 4
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xa238) /\ read SP s = sp /\
          read S5 s = word n /\ read S4 s = seed /\ read events s = e)
     (\s. read PC s = word(pc + mldsa44_polyvecl_uniform_gamma1) /\ read RA s = word(pc+0xa258) /\
          C_ARGUMENTS [word_add sp (word 0x9c20); seed; word(4*n)] s /\
          read events s = CONS (EventJump(word(pc+0xa254),word(pc + mldsa44_polyvecl_uniform_gamma1),T)) e)
     (MAYCHANGE [PC; RA; A0; A1; A2] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NONCE_CALL = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_NONCE_CALL_STMT;;

let MLDSA44_SIGN_RETRY_EXEC = MLDSA_SIGNING_EXEC "signature_44_retry" (0xaa1c,0xaa40);;

(* On a rejected attempt the BLTU tests low16 of the OLD counter.
   The preceding increment establishes the counter for the next attempt.
   After the last rejection the common error path clears the signature. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_REJECTED_ATTEMPT_STMT =
 `!n pc e. n < mld_max_signing_attempts 4
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xaa1c) /\ read S5 s = word n /\
          read S2 s = word 0x3ffd /\ read S10 s = word 0xffffffff /\ read events s = e)
     (\s. read S5 s = word(n+1) /\
          (if n+1 < mld_max_signing_attempts 4 then
             read PC s = word(pc+0xa238) /\ read S10 s = word 0xffffffff /\
             read events s = APPEND
               [EventJump(word(pc+0xaa30),word(pc+0xa238),T);
                EventJump(word(pc+0xaa20),word(pc+0xaa24),F)] e
           else read PC s = word(pc+0xaa40) /\ read S10 s = word 0xfffffffc /\
             read events s = APPEND
               [EventJump(word(pc+0xaa38),word(pc+0xaa40),T);
                EventJump(word(pc+0xaa30),word(pc+0xaa34),F);
                EventJump(word(pc+0xaa20),word(pc+0xaa24),F)] e))
     (MAYCHANGE [PC; A0; S5; S10] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_REJECTED_ATTEMPT = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_REJECTED_ATTEMPT_STMT;;

(* The common decision also tests non-retry statuses. A zero result skips
   the signature wipe. A nonzero result other than -1 reaches the wipe
   without advancing the attempt index. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_COMPLETED_ATTEMPT_STMT =
 `!pc status e. ~(status:int32 = word 0xffffffff)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xaa1c) /\ read S10 s = status /\ read events s = e)
     (\s. read PC s = word(pc + (if status = word 0 then 0xaa58 else 0xaa40)) /\
          read events s = APPEND
            [EventJump(word(pc+0xaa3c),word(pc + (if status = word 0 then 0xaa58 else 0xaa40)),
                       (status = word 0));
             EventJump(word(pc+0xaa20),word(pc+0xaa3c),T)] e)
     (MAYCHANGE [PC; A0] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_COMPLETED_ATTEMPT = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_COMPLETED_ATTEMPT_STMT;;

let MLDSA44_SIGN_WIPE_EXEC = MLDSA_SIGNING_EXEC "signature_44_wipe" (0xaa40,0xaa58);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_WIPE_CALL_STMT =
 `!pc sig e. aligned 4 (word pc:int32)
    ==> ensures riscv
     (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
          read PC s = word(pc+0xaa40) /\ read S1 s = sig /\ read events s = e)
     (\s. read PC s = word(pc + plt_memset) /\ read RA s = word(pc+0xaa58) /\
          C_ARGUMENTS [sig; word 0; word 2420] s /\
          read events s = CONS(EventJump(word(pc+0xaa54),word(pc + plt_memset),T)) e)
     (MAYCHANGE [PC; A0; A1; A2; RA] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_WIPE_CALL = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_WIPE_CALL_STMT;;
