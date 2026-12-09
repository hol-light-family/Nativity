(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_65_87_api.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_65_87_fips204_model_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_prefix.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_VERIFY_PREHASH_WIDE_CHECK_STMT =
 `!h c p. (h = 0 \/ mld_domain_separation_prefix_length h c p = 0 <=>
            ~mld_prehash_valid h p \/ 255 < c) /\
           (~(h = 0) /\ ~(mld_domain_separation_prefix_length h c p = 0) <=>
            mld_prehash_valid h p /\ c <= 255)`;;

let MLDSA_VERIFY_PREHASH_WIDE_CHECK = assume_spec MLDSA_VERIFY_PREHASH_WIDE_CHECK_STMT;;

let MLDSA_VERIFY_PREHASH_WIDE_PREFIX_STMT =
 `!h (ctx:byte list) (ph:byte list).
        mld_prehash_valid h (LENGTH ph) /\ LENGTH ctx <= 255
        ==> mld_domain_separation_prefix_length h (LENGTH ctx) (LENGTH ph) =
            LENGTH(mld_domain_separation_prefix h ctx ph) /\
            LENGTH(mld_domain_separation_prefix h ctx ph) =
            LENGTH ctx + LENGTH ph + 13 /\
            !p pk sg.
              hash_mldsa_verify p pk (mld_prehash_oid h) ph sg ctx =
              mldsa_verify_internal p pk
               (mld_domain_separation_prefix h ctx ph) sg`;;

let MLDSA_VERIFY_PREHASH_WIDE_PREFIX = assume_spec MLDSA_VERIFY_PREHASH_WIDE_PREFIX_STMT;;

let MLDSA_VERIFY65_PREHASH_FIPS204_STMT =
 `!sg key h (cl:byte list) (pl:byte list).
    (if ~mld_prehash_valid h (LENGTH pl)
     then word_zx MLD_ERR_INVALID_ARG
     else word_zx (mld_verify_status
       (hash_mldsa_verify mldsa65 (list_of_seq key 1952)
         (mld_prehash_oid h) pl (list_of_seq sg 3309) cl))):int32 =
    if h=0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0
    then word 0xfffffff7
    else if mldsa_verify65_ok sg key
      (mldsa_verify65_mu (word 0) key [] (mld_domain_separation_prefix h cl pl) 0)
    then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY65_PREHASH_FIPS204 = assume_spec MLDSA_VERIFY65_PREHASH_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

let MLDSA_VERIFY87_PREHASH_FIPS204_STMT =
 `!sg key h (cl:byte list) (pl:byte list).
    (if ~mld_prehash_valid h (LENGTH pl)
     then word_zx MLD_ERR_INVALID_ARG
     else word_zx (mld_verify_status
       (hash_mldsa_verify mldsa87 (list_of_seq key 2592)
         (mld_prehash_oid h) pl (list_of_seq sg 4627) cl))):int32 =
    if h=0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0
    then word 0xfffffff7
    else if mldsa_verify87_ok sg key
      (mldsa_verify87_mu (word 0) key [] (mld_domain_separation_prefix h cl pl) 0)
    then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY87_PREHASH_FIPS204 = assume_spec MLDSA_VERIFY87_PREHASH_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig ph phlen ctx ctxlen pk hashalg sigl phl ctxl pkl HA
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 3309 /\ LENGTH phl = phlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 1952 /\
          phlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          HA = val(word_zx hashalg:int32) /\
          ALL (nonoverlapping (word_sub stackpointer (word 45616),45616))
              [(sig,3309); (ph,phlen); (ctx,ctxlen); (pk,1952);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_verify_pre_hash_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; ph; word phlen; ctx; word ctxlen; pk;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,3309)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(ph,phlen)) s = num_of_bytelist phl /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,1952)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    (if ~mld_prehash_valid HA phlen
                     then MLD_ERR_INVALID_ARG
                     else mld_verify_status
                           (hash_mldsa_verify mldsa65 pkl
                             (mld_prehash_oid HA) phl sigl ctxl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 45616),45616)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig ph phlen ctx ctxlen pk hashalg sigl phl ctxl pkl HA
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 4627 /\ LENGTH phl = phlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 2592 /\
          phlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          HA = val(word_zx hashalg:int32) /\
          ALL (nonoverlapping (word_sub stackpointer (word 74544),74544))
              [(sig,4627); (ph,phlen); (ctx,ctxlen); (pk,2592);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_pre_hash_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; ph; word phlen; ctx; word ctxlen; pk;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,4627)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(ph,phlen)) s = num_of_bytelist phl /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,2592)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    (if ~mld_prehash_valid HA phlen
                     then MLD_ERR_INVALID_ARG
                     else mld_verify_status
                           (hash_mldsa_verify mldsa87 pkl
                             (mld_prehash_oid HA) phl sigl ctxl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74544),74544)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
