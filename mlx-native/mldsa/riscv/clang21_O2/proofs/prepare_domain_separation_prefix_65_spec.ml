(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix.ml";;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_prefix_full_statement
    (layout "mldsa65_prepare_domain_separation_prefix")
    (layout "mldsa65_prepare_domain_separation_prefix_jump_table")
    (layout "data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix")
    (layout "rodata_mld_get_hash_oid65_oid_map");;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT =
  assume_spec MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

needs "mldsa/riscv/lib/signing_prefix_projection_spec.ml";;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_prefix_public_projection_stmt false MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_prefix_public_projection_stmt true MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/signing_prefix_common.ml";;

needs "mldsa/riscv/lib/signing_prefix_projection.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;
needs "mldsa/model/mldsa_native_prefix.ml";;

let MLDSA_PREFIX65_EXEC =
  MLDSA_SIGNING_EXEC "mldsa65_prepare_domain_separation_prefix"
    (layout_range "mldsa65_prepare_domain_separation_prefix");;

let MLDSA_NATIVE_CLANG21_O2_PREFIX_JUMP_WORDS_65 = mldsa_prefix_jump_words
  (layout "mldsa65_prepare_domain_separation_prefix_jump_table");;

let MLDSA_NATIVE_CLANG21_O2_PREFIX_OID_BYTES_65 = mldsa_prefix_oid_bytes
  (layout "rodata_mld_get_hash_oid65_oid_map");;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_DISPATCH  = assuming_proofs (fun () ->
  mldsa_prefix_dispatch_cases MLDSA_PREFIX65_EXEC (layout "mldsa65_prepare_domain_separation_prefix")
    (layout "mldsa65_prepare_domain_separation_prefix_jump_table")
    MLDSA_NATIVE_CLANG21_O2_PREFIX_JUMP_WORDS_65);;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_RELATIVE = assume_spec MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT =
  PROVE_HYP MLDSA_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_RELATIVE;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT  = assuming_proofs (fun () ->
  mldsa_signing_public_projection false
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT  = assuming_proofs (fun () ->
  mldsa_prefix_public_projection true
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!(mf:int32) mc (mr:int32) ea el ev.
     memcpy_full_contract mc ea el ev
     ==> !prefix ph phlen ctx ctxlen hashalg C P pc stackpointer
          returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mc /\
          ALL (nonoverlapping (prefix,332))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el);
            (word_sub stackpointer (word 32),32)] /\
          ALL (nonoverlapping (word_sub stackpointer (word 32),32))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s =
                    word(pc + mldsa65_prepare_domain_separation_prefix) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [prefix; ph; word phlen; ctx; word ctxlen;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(ctx,ctxlen)) s = C /\
                    read (memory :> bytes(ph,phlen)) s = P)
               (\s. read PC s = returnaddress /\
                    let h = val(word_zx hashalg:int32) in
                    let len = mld_domain_separation_prefix_length h ctxlen
                               phlen in
                    C_RETURN s = word len /\
                    (~(len = 0)
                     ==> read (memory :> bytes(prefix,len)) s =
                         num_of_bytelist
                          (mld_domain_separation_prefix h
                            (bytelist_of_num ctxlen C)
                            (bytelist_of_num phlen P))))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(prefix,332);
                  memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!(mf:int32) mc (mr:int32) ea el ev.
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
         forall e prefix ph phlen ctx ctxlen hashalg C P pc stackpointer
                returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mc /\
          ALL (nonoverlapping (prefix,332))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el);
            (word_sub stackpointer (word 32),32)] /\
          ALL (nonoverlapping (word_sub stackpointer (word 32),32))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s =
                    word(pc + mldsa65_prepare_domain_separation_prefix) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [prefix; ph; word phlen; ctx; word ctxlen;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read (memory :> bytes(ctx,ctxlen)) s = C /\
                    read (memory :> bytes(ph,phlen)) s = P /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (let h = val(word_zx hashalg:int32) in
                    let len = mld_domain_separation_prefix_length h ctxlen
                               phlen in
                    C_RETURN s = word len /\
                    (~(len = 0)
                     ==> read (memory :> bytes(prefix,len)) s =
                         num_of_bytelist
                          (mld_domain_separation_prefix h
                            (bytelist_of_num ctxlen C)
                            (bytelist_of_num phlen P)))) /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events prefix ph phlen ctx ctxlen hashalg mc pc
                              (word_sub stackpointer (word 32)) returnaddress /\
                       memaccess_inbounds e2
                        [prefix,332; ctx,ctxlen; ph,phlen;
                         word_sub stackpointer (word 32),32;
                         word(pc + got_memcpy),4; ea,el;
                         word(pc +
                          mldsa65_prepare_domain_separation_prefix_jump_table),
                         52;
                         word(pc +
                          data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix),
                         48;
                         word(pc +
                          mldsa65_prepare_domain_separation_prefix_oid_map),
                         192]
                        [prefix,332; word_sub stackpointer (word 32),32]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(prefix,332);
                  memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!(mf:int32) mc (mr:int32) ea el ev.
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
         forall e prefix ph phlen ctx ctxlen hashalg pc stackpointer
                returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mc /\
          ALL (nonoverlapping (prefix,332))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el);
            (word_sub stackpointer (word 32),32)] /\
          ALL (nonoverlapping (word_sub stackpointer (word 32),32))
           [(word pc,libmldsa_size); (ctx,ctxlen); (ph,phlen);
            (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s =
                    word(pc + mldsa65_prepare_domain_separation_prefix) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [prefix; ph; word phlen; ctx; word ctxlen;
                                 hashalg] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events prefix ph phlen ctx ctxlen hashalg mc pc
                              (word_sub stackpointer (word 32)) returnaddress /\
                       memaccess_inbounds e2
                        [prefix,332; ctx,ctxlen; ph,phlen;
                         word_sub stackpointer (word 32),32;
                         word(pc + got_memcpy),4; ea,el;
                         word(pc +
                          mldsa65_prepare_domain_separation_prefix_jump_table),
                         52;
                         word(pc +
                          data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix),
                         48;
                         word(pc +
                          mldsa65_prepare_domain_separation_prefix_oid_map),
                         192]
                        [prefix,332; word_sub stackpointer (word 32),32]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(prefix,332);
                  memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
