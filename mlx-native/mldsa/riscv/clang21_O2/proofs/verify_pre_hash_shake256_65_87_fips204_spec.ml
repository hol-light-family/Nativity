(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_shake256_65_87_api.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_65_87_fips204_model_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let verify_shake256_fips_status cfg hash_status =
  let term = verify_shake256_term cfg in
  prove
   (term `!sg key m (cl:byte list).
      (word_zx (mld_verify_status
        (hash_mldsa_verify vh_fips_param (list_of_seq key vh_pkbytes)
          (mldsa_oid 12) (mldsa_h m 64) (list_of_seq sg vh_sigbytes) cl))):int32 =
      if 255 < LENGTH cl then word 0xfffffff7
      else if vh_ok sg key
        ((vh_mu (word 0:int32) key ([]:byte list)
           (mld_domain_separation_prefix 12 cl (mldsa_h m 64)) 0):num)
      then word 0 else word 0xfffffffa`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hash_mldsa_verify] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[mld_verify_status;MLD_ERR_INVALID_ARG] THEN
      CONV_TAC WORD_REDUCE_CONV;
      MP_TAC(SPECL [`sg:num->byte`;`key:num->byte`;`[]:byte list`;
        `mld_domain_separation_prefix 12 cl (mldsa_h m 64)`] hash_status) THEN
      REWRITE_TAC[mld_domain_separation_prefix;APPEND;mld_prehash_oid;mldsa_oid] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]);;

let verify_shake256_fips_tac cfg hash_status correct =
  REWRITE_TAC[verify_shake256_fips_status cfg hash_status] THEN
  MATCH_ACCEPT_TAC (MLD_FIPS204_DISCHARGE correct);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigl ml ctxl pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 3309 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 1952 /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          ALL (nonoverlapping (word_sub stackpointer (word 45712),45712))
              [(sig,3309); (m,mlen); (ctx,ctxlen); (pk,1952);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_verify_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,3309)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,1952)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (hash_mldsa_verify mldsa65 pkl (mldsa_oid 12)
                       (mldsa_h ml 64) sigl ctxl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 45712),45712)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig m mlen ctx ctxlen pk sigl ml ctxl pkl pc
                 stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 4627 /\ LENGTH ml = mlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 2592 /\
          mlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          ALL (nonoverlapping (word_sub stackpointer (word 74640),74640))
              [(sig,4627); (m,mlen); (ctx,ctxlen); (pk,2592);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_pre_hash_shake256) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; m; word mlen; ctx; word ctxlen; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,4627)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,2592)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    mld_verify_status
                     (hash_mldsa_verify mldsa87 pkl (mldsa_oid 12)
                       (mldsa_h ml 64) sigl ctxl))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74640),74640)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
