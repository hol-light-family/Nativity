(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_44_api.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_prefix.ml";;
needs "mldsa/model/mldsa_native_fips202.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigb pkb M C PH PRE pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          PH = num_of_bytelist(list_of_seq (mld_shake256_byte mlen M) 64) /\
          PRE = num_of_bytelist
                 (mld_domain_separation_prefix 12
                   (bytelist_of_num ctxlen C) (bytelist_of_num 64 PH)) /\
          (ctxlen <= 255
           ==> mld_matrix_terminates 4 4
                (num_of_bytelist(list_of_seq pkb 32)) /\
               mld_poly_challenge_terminates 39 32
                (num_of_bytelist(list_of_seq sigb 32))) /\
          ALL (nonoverlapping (word_sub stackpointer (word 30320),30320))
              [(sig,2420); (m,mlen); (ctx,ctxlen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2420
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(m,mlen)) s = M /\
                    read (memory :> bytes(ctx,ctxlen)) s = C /\
                    (!j. j < 1312
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j))
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if 255 < ctxlen then word 4294967287
                     else if mld_verify_internal_ok 4 4 32
                           mld_polyz_unpack_17 576 130994
                           mld_poly_use_hint_88 mld_polyw1_pack_88 192 80 39
                           sigb pkb
                       (mld_verify_mu 1312 pkb 0 0 (ctxlen + 77) PRE)
                     then word 0 else word 4294967290))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 30320),30320)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e sig m mlen ctx ctxlen pk sigb pkb M C PH PRE pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          PH = num_of_bytelist(list_of_seq (mld_shake256_byte mlen M) 64) /\
          PRE = num_of_bytelist
                 (mld_domain_separation_prefix 12
                   (bytelist_of_num ctxlen C) (bytelist_of_num 64 PH)) /\
          (ctxlen <= 255
           ==> mld_matrix_terminates 4 4
                (num_of_bytelist(list_of_seq pkb 32)) /\
               mld_poly_challenge_terminates 39 32
                (num_of_bytelist(list_of_seq sigb 32))) /\
          ALL (nonoverlapping (word_sub stackpointer (word 30320),30320))
              [(sig,2420); (m,mlen); (ctx,ctxlen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2420
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(m,mlen)) s = M /\
                    read (memory :> bytes(ctx,ctxlen)) s = C /\
                    (!j. j < 1312
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if 255 < ctxlen then word 4294967287
                     else if mld_verify_internal_ok 4 4 32
                           mld_polyz_unpack_17 576 130994
                           mld_poly_use_hint_88 mld_polyw1_pack_88 192 80 39
                           sigb pkb
                       (mld_verify_mu 1312 pkb 0 0 (ctxlen + 77) PRE)
                     then word 0 else word 4294967290) /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events sig m mlen ctx ctxlen pk sigb pkb M C
                            mf mc pc
                            (word_sub stackpointer (word 30320))
                            returnaddress /\
                       memaccess_inbounds e2
                        [sig,2420; m,mlen; ctx,ctxlen; pk,1312;
                         word_sub stackpointer (word 30320),30320;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024;
                         word(pc +
                          rodata_mld_get_hash_oid44_oid_map_shake256),
                         11]
                        [word_sub stackpointer (word 30320),30320]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 30320),30320)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e sig m mlen ctx ctxlen pk sigb pkb M C PH PRE pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          PH = num_of_bytelist(list_of_seq (mld_shake256_byte mlen M) 64) /\
          PRE = num_of_bytelist
                 (mld_domain_separation_prefix 12
                   (bytelist_of_num ctxlen C) (bytelist_of_num 64 PH)) /\
          (ctxlen <= 255
           ==> mld_matrix_terminates 4 4
                (num_of_bytelist(list_of_seq pkb 32)) /\
               mld_poly_challenge_terminates 39 32
                (num_of_bytelist(list_of_seq sigb 32))) /\
          ALL (nonoverlapping (word_sub stackpointer (word 30320),30320))
              [(sig,2420); (m,mlen); (ctx,ctxlen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2420
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(m,mlen)) s = M /\
                    read (memory :> bytes(ctx,ctxlen)) s = C /\
                    (!j. j < 1312
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events sig m mlen ctx ctxlen pk sigb pkb M C
                            mf mc pc
                            (word_sub stackpointer (word 30320))
                            returnaddress /\
                       memaccess_inbounds e2
                        [sig,2420; m,mlen; ctx,ctxlen; pk,1312;
                         word_sub stackpointer (word 30320),30320;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024;
                         word(pc +
                          rodata_mld_get_hash_oid44_oid_map_shake256),
                         11]
                        [word_sub stackpointer (word 30320),30320]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 30320),30320)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
