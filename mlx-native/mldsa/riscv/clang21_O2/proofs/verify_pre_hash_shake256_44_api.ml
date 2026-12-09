(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_44_api.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

(* The wrapper subtracts 448 and aligns SP down to 32. At the resulting
   SP it keeps the 64-byte digest followed by the 332-byte prefix buffer.
   SHAKE256 and verify_internal use this SP in succession. Their contracts
   require 560 and 29856 bytes below it, respectively. For a 16-byte
   aligned incoming SP the total is 30304 or 30320 bytes. *)
let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig msg ctx pk key sg (m:byte list) (cl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH m<2 EXP 32 /\ LENGTH cl<2 EXP 32 /\
    (LENGTH cl <= 255 ==>
       mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
       mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32))) /\
    ALL (nonoverlapping (word_sub sp (word 30320),30320))
        [word pc,libmldsa_size;pk,1312;sig,2420;msg,LENGTH m;ctx,LENGTH cl;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_pre_hash_shake256) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH cl);pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if 255 < LENGTH cl then word 0xfffffff7
              else if mldsa_verify44_ok sg key
                (mldsa_verify44_mu (word 0) key []
                  (mld_domain_separation_prefix 12 cl (mldsa_h m 64)) 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 30320),30320;pk,1312;sig,2420;msg,LENGTH m;ctx,LENGTH cl;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + rodata_mld_get_hash_oid44_oid_map_shake256),11;
              word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub sp (word 30320),30320])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 30320),30320)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true
    MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig msg ctx pk key sg (m:byte list) (cl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH m<2 EXP 32 /\ LENGTH cl<2 EXP 32 /\
    ALL (nonoverlapping (word_sub sp (word 30320),30320))
        [word pc,libmldsa_size;pk,1312;sig,2420;msg,LENGTH m;ctx,LENGTH cl;ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_pre_hash_shake256) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH cl);pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s = word_zx (mld_verify_status
             (hash_mldsa_verify mldsa44 (list_of_seq key 1312) (mldsa_oid 12)
               (mldsa_h m 64) (list_of_seq sg 2420) cl)))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 30320),30320)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_digest_call_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_core_call_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_return_spec.ml";;

