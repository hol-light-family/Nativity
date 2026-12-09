(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_prefix_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\
                     memset_full_contract mf ea el ev
    ==> !pc sp buf sig ctx ctxlen pk (mr:int32) key sg cl digest.
      aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
      aligned 16 buf /\ aligned 4 mc /\ aligned 4 mf /\
      ctxlen <= 255 /\ LENGTH cl = ctxlen /\ LENGTH digest = 64 /\
      mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
      mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32)) /\
      ALLPAIRS nonoverlapping
        [word_add buf (word 64),332; word_sub buf (word 0x74a0),0x74a0]
        [buf,64; word_sub sp (word 24),24; ctx,ctxlen;
         sig,2420; pk,1312; word pc,libmldsa_size; ea,el]
      ==> ?delta. !e ra r0 r1 r2 r3 r4.
        ensures riscv
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+0xbb1c) /\ read SP s = buf /\
               read S0 s = sp /\ read S1 s = pk /\ read S2 s = sig /\
               read S3 s = word ctxlen /\ read S4 s = ctx /\
               (!i. i < 1312 ==> read (memory :> bytes8(word_add pk (word i))) s = key i) /\
               (!i. i < 2420 ==> read (memory :> bytes8(word_add sig (word i))) s = sg i) /\
               read (memory :> bytes(ctx,ctxlen)) s = num_of_bytelist cl /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_44_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
               read PC s = word(pc+0xbbac) /\ read SP s = buf /\ read S0 s = sp /\
               read S1 s =
                 (if mldsa_verify44_ok sg key
                       (mldsa_verify44_mu (word 0) key []
                          (mld_domain_separation_prefix 12 cl digest) 0)
                  then word 0 else word 0xfffffffa) /\
               read (memory :> bytes(buf,64)) s = num_of_bytelist digest /\
               rv32_verify_shake256_44_spills s sp ra r0 r1 r2 r3 r4 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read events s = APPEND delta e /\
               memaccess_inbounds delta
                 [word_sub buf (word 0x74a0),0x74a0; word_add buf (word 64),332;
                  buf,64; ctx,ctxlen; sig,2420; pk,1312; ea,el;
                  word(pc + rodata_mld_get_hash_oid44_oid_map_shake256),11; word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                  word(pc + got_memset),4; word(pc + got_memcpy),4]
                 [word_sub buf (word 0x74a0),0x74a0; word_add buf (word 64),332])
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1;S4] ,,
           MAYCHANGE [memory :> bytes(word_sub buf (word 0x74a0),0x74a0);
                      memory :> bytes(word_add buf (word 64),332)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CORE_CALL_STMT;;
