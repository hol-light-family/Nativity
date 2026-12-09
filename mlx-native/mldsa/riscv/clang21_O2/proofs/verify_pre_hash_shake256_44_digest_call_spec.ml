(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_digest_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/sampler_stack_spec.ml";;

(* SHAKE absorbs the original message and returns its first 64 output bytes
   at the verifier's aligned SP. The context and its length survive the call
   in S4 and S3. The caller's return address survives in its spill slot. *)
let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp ra sig msg mlen ctx ctxlen pk (mc:int32) (mr:int32).
    let localsp = word_and (word_sub sp (word 448)) (word 0xffffffe0) in
    let scratch = word_sub localsp (word 560) in
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mf /\ mlen < 2 EXP 32 /\
    ALLPAIRS nonoverlapping [word_sub sp (word 448),448;localsp,64;scratch,560]
                            [word pc,libmldsa_size;msg,mlen;ea,el]
    ==> ?delta. !e m old_s0 old_s1 old_s2 old_s3 old_s4. LENGTH m = mlen ==>
    ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_pre_hash_shake256) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word mlen;ctx;word ctxlen;pk] s /\
           read S0 s = old_s0 /\ read S1 s = old_s1 /\ read S2 s = old_s2 /\
           read S3 s = old_s3 /\ read S4 s = old_s4 /\
           read(memory :> bytes(msg,mlen)) s = num_of_bytelist m /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. ALL (\(a,bs). bytes_loaded s a bs)
             (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+0xbb1c) /\ read SP s = localsp /\
           read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
           read S3 s = word ctxlen /\ read S4 s = ctx /\
           read(memory :> bytes32(word_sub sp (word 4))) s = ra /\
           read(memory :> bytes32(word_sub sp (word 8))) s = old_s0 /\
           read(memory :> bytes32(word_sub sp (word 12))) s = old_s1 /\
           read(memory :> bytes32(word_sub sp (word 16))) s = old_s2 /\
           read(memory :> bytes32(word_sub sp (word 20))) s = old_s3 /\
           read(memory :> bytes32(word_sub sp (word 24))) s = old_s4 /\
           read(memory :> bytes(localsp,64)) s = num_of_bytelist(mldsa_h m 64) /\
           read(memory :> bytes(msg,mlen)) s = num_of_bytelist m /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = APPEND delta e /\
           memaccess_inbounds delta
             [localsp,64;msg,mlen;scratch,560;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;ea,el]
             [localsp,64;scratch,560;word_sub sp (word 24),24])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 448),448);
                  memory :> bytes(localsp,64);memory :> bytes(scratch,560)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_DIGEST_CALL_STMT;;
