(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_44_api_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig ph ctx pk h key sg (cl:byte list) (pl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH cl<2 EXP 32 /\ LENGTH pl<2 EXP 32 /\ h<2 EXP 32 /\
    ALL (nonoverlapping (word_sub sp (word 30224),30224))
        [word pc,libmldsa_size;pk,1312;sig,2420;ph,LENGTH pl;ctx,LENGTH cl;ea,el]
    ==>
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_pre_hash_internal) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word(LENGTH pl);ctx;word(LENGTH cl);pk;word h] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ph,LENGTH pl)) s = num_of_bytelist pl /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if ~mld_prehash_valid h (LENGTH pl)
              then word_zx MLD_ERR_INVALID_ARG
              else word_zx (mld_verify_status
                (hash_mldsa_verify mldsa44 (list_of_seq key 1312)
                  (mld_prehash_oid h) pl (list_of_seq sg 2420) cl))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 30224),30224)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_fips204_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;
needs "mldsa/model/mldsa_native_prefix.ml";;
needs "mldsa/model/mldsa_native_errors.ml";;

let MLDSA_VERIFY44_PREHASH_CHECK_STMT =
 `!h c p. (h = 0 \/ mld_domain_separation_prefix_length h c p = 0 <=>
            ~mld_prehash_valid h p \/ 255 < c) /\
           (~(h = 0) /\ ~(mld_domain_separation_prefix_length h c p = 0) <=>
            mld_prehash_valid h p /\ c <= 255)`;;

let MLDSA_VERIFY44_PREHASH_CHECK = assume_spec MLDSA_VERIFY44_PREHASH_CHECK_STMT;;

let MLDSA_VERIFY44_PREHASH_PREFIX_STMT =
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

let MLDSA_VERIFY44_PREHASH_PREFIX = assume_spec MLDSA_VERIFY44_PREHASH_PREFIX_STMT;;

let MLDSA_VERIFY44_PREHASH_FIPS204_STMT =
 `!sg key h (cl:byte list) (pl:byte list).
    (if ~mld_prehash_valid h (LENGTH pl)
     then word_zx MLD_ERR_INVALID_ARG
     else word_zx (mld_verify_status
       (hash_mldsa_verify mldsa44 (list_of_seq key 1312)
         (mld_prehash_oid h) pl (list_of_seq sg 2420) cl))):int32 =
    if h=0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0
    then word 0xfffffff7
    else if mldsa_verify44_ok sg key
      (mldsa_verify44_mu (word 0) key [] (mld_domain_separation_prefix h cl pl) 0)
    then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY44_PREHASH_FIPS204 = assume_spec MLDSA_VERIFY44_PREHASH_FIPS204_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig ph phlen ctx ctxlen pk hashalg sigl phl ctxl pkl HA
                 pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          LENGTH sigl = 2420 /\ LENGTH phl = phlen /\ LENGTH ctxl = ctxlen /\
          LENGTH pkl = 1312 /\
          phlen < 2 EXP 32 /\ ctxlen < 2 EXP 32 /\
          HA = val(word_zx hashalg:int32) /\
          ALL (nonoverlapping (word_sub stackpointer (word 30224),30224))
              [(sig,2420); (ph,phlen); (ctx,ctxlen); (pk,1312);
               (word pc,libmldsa_size); (word(pc + got_memset),4);
                (word(pc + got_memcpy),4);
               (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_verify_pre_hash_internal) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; ph; word phlen; ctx; word ctxlen; pk;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(sig,2420)) s = num_of_bytelist sigl /\
                    read (memory :> bytes(ph,phlen)) s = num_of_bytelist phl /\
                    read (memory :> bytes(ctx,ctxlen)) s =
                    num_of_bytelist ctxl /\
                    read (memory :> bytes(pk,1312)) s = num_of_bytelist pkl)
               (\s. read PC s = returnaddress /\
                    word_zx(C_RETURN s) =
                    (if ~mld_prehash_valid HA phlen
                     then MLD_ERR_INVALID_ARG
                     else mld_verify_status
                           (hash_mldsa_verify mldsa44 pkl
                             (mld_prehash_oid HA) phl sigl ctxl)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 30224),30224)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 =
  assume_spec MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT;;
