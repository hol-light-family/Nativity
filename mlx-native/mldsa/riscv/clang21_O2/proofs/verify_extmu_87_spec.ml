(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_87_projections_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT  = assuming_proofs (fun () ->
  mldsa_verify_extmu_large_full
    MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT
    "verify_extmu_87" (layout "mldsa87_verify_extmu")
    (layout "mldsa87_verify_internal") mldsa_verify87_mu
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = assume_spec MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !sig mu pk sigb pkb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 8 7
           (num_of_bytelist(list_of_seq pkb 32)) /\
          mld_poly_challenge_terminates 60 64
           (num_of_bytelist(list_of_seq sigb 64)) /\
          ALL (nonoverlapping (word_sub stackpointer (word 74176),74176))
              [(sig,4627); (mu,64); (pk,2592); (word pc,libmldsa_size);
               (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 4627
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2592
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j))
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if mld_verify_internal_ok 8 7 64
                           mld_polyz_unpack_19 640 524168
                           mld_poly_use_hint_32 mld_polyw1_pack_32 128 75 60
                           sigb pkb MU
                     then word 0 else word 4294967290))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74176),74176)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e sig mu pk sigb pkb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 8 7
           (num_of_bytelist(list_of_seq pkb 32)) /\
          mld_poly_challenge_terminates 60 64
           (num_of_bytelist(list_of_seq sigb 64)) /\
          ALL (nonoverlapping (word_sub stackpointer (word 74176),74176))
              [(sig,4627); (mu,64); (pk,2592); (word pc,libmldsa_size);
               (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 4627
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2592
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if mld_verify_internal_ok 8 7 64
                           mld_polyz_unpack_19 640 524168
                           mld_poly_use_hint_32 mld_polyw1_pack_32 128 75 60
                           sigb pkb MU
                     then word 0 else word 4294967290) /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events sig mu pk sigb pkb MU mf pc
                            (word_sub stackpointer (word 74176))
                            returnaddress /\
                       memaccess_inbounds e2
                        [sig,4627; mu,64; pk,2592;
                         word_sub stackpointer (word 74176),74176;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024]
                        [word_sub stackpointer (word 74176),74176]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74176),74176)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e sig mu pk sigb pkb MU pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 8 7
           (num_of_bytelist(list_of_seq pkb 32)) /\
          mld_poly_challenge_terminates 60 64
           (num_of_bytelist(list_of_seq sigb 64)) /\
          ALL (nonoverlapping (word_sub stackpointer (word 74176),74176))
              [(sig,4627); (mu,64); (pk,2592); (word pc,libmldsa_size);
               (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa87_verify_extmu) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [sig; mu; pk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 4627
                         ==> read(memory :> bytes8(word_add sig (word j))) s =
                             sigb j) /\
                    read (memory :> bytes(mu,64)) s = MU /\
                    (!j. j < 2592
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             pkb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events sig mu pk sigb pkb MU mf pc
                            (word_sub stackpointer (word 74176))
                            returnaddress /\
                       memaccess_inbounds e2
                        [sig,4627; mu,64; pk,2592;
                         word_sub stackpointer (word 74176),74176;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024]
                        [word_sub stackpointer (word 74176),74176]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(word_sub stackpointer (word 74176),74176)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
