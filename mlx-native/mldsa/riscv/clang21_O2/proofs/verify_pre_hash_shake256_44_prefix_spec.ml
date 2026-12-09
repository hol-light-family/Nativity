(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_44_spec.ml";;

let MLDSA_VERIFY_PRE_HASH_SHAKE256_44_PREFIX_EXEC =
  MLDSA_SIGNING_EXEC "verify_pre_hash_shake256_44_prefix" (0xbb1c,0xbba8);;

let rv32_verify_shake256_44_spills = new_definition
 `rv32_verify_shake256_44_spills (s:riscvstate) sp ra r0 r1 r2 r3 r4 <=>
    read (memory :> bytes32(word_sub sp (word 4))) s = ra /\
    read (memory :> bytes32(word_sub sp (word 8))) s = r0 /\
    read (memory :> bytes32(word_sub sp (word 12))) s = r1 /\
    read (memory :> bytes32(word_sub sp (word 16))) s = r2 /\
    read (memory :> bytes32(word_sub sp (word 20))) s = r3 /\
    read (memory :> bytes32(word_sub sp (word 24))) s = r4`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_PREFIX_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev
    ==> !pc sp buf sig ctx ctxlen pk (mf:int32) (mr:int32).
      aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
      aligned 16 buf /\ aligned 4 mc /\ ctxlen < 2 EXP 32 /\
      ALLPAIRS nonoverlapping [word_add buf (word 64),332]
        [buf,64; word_sub sp (word 24),24; ctx,ctxlen;
         sig,2420; pk,1312; word pc,libmldsa_size; ea,el]
      ==> ?delta. !e cl digest ra r0 r1 r2 r3 r4.
        LENGTH cl = ctxlen /\ LENGTH digest = 64
        ==> ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+0xbb1c) /\ read SP s = buf /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_44_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read SP s = buf /\ read S0 s = sp /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_44_spills s sp ra r0 r1 r2 r3 r4 /\
               (if 255 < ctxlen then
                  read PC s = word(pc+0xbbac) /\ read S1 s = word 0xfffffff7
                else
                  read PC s = word(pc + mldsa44_verify_internal) /\ read RA s = word(pc+0xbba8) /\
                  C_ARGUMENTS [sig;word_add buf (word 64);word(77+ctxlen);
                               word 0;word 0;pk;word 0] s /\
                  read (memory :> bytes(word_add buf (word 64),77+ctxlen)) s =
                    num_of_bytelist(mld_domain_separation_prefix 12 cl digest)) /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [word_add buf (word 64),332; ctx,ctxlen; buf,64;
                  word(pc + rodata_mld_get_hash_oid44_oid_map_shake256),11; word(pc + got_memcpy),4; ea,el]
                 [word_add buf (word 64),332])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4] ,,
           MAYCHANGE [memory :> bytes(word_add buf (word 64),332)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_PREFIX = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_PREFIX_STMT;;
