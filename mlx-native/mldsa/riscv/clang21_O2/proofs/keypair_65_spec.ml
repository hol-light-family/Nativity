(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_public.ml";;

let mldsa65_keypair_statements =
  mldsa_rv32_keypair_public_spec false 65 6 5 1952 4032
    (layout "mldsa65_keypair") (layout "mldsa65_keypair_internal") 43408;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT = let t,_,_=mldsa65_keypair_statements in t;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT = let _,t,_=mldsa65_keypair_statements in t;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT = let _,_,t=mldsa65_keypair_statements in t;;

needs "mldsa/riscv/clang21_O2/proofs/keypair_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> !pk sk pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          (!SEED. SEED < 2 EXP 256
                  ==> mld_matrix_terminates 6 5
                       (mld_keypair_rho 6 5 SEED) /\
                      mld_keypair_terminates_65 SEED) /\
          PAIRWISE nonoverlapping
           [(pk,1952); (sk,4032);
            (word_sub stackpointer (word 43488),43488)] /\
          ALLPAIRS nonoverlapping
           [(pk,1952); (sk,4032); (word_sub stackpointer (word 43488),43488)]
           [(word pc,libmldsa_size); (word(pc + got_memset),4);
            (word(pc + got_memcpy),4); (word(pc + got_randombytes),4);
             (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_keypair) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev)
               (\s. read PC s = returnaddress /\
                    ?SEED.
                      SEED < 2 EXP 256 /\
                      (C_RETURN s = word 0 \/
                       C_RETURN s = word 4294967293) /\
                      (C_RETURN s = word 0
                       ==> (!j. j < 1952
                                ==> read(memory :> bytes8
                                          (word_add pk (word j))) s =
                                    mld_keypair_pk_65 SEED j) /\
                           (!j. j < 4032
                                ==> read(memory :> bytes8
                                          (word_add sk (word j))) s =
                                    mld_keypair_sk_65 SEED j)))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1952); memory :> bytes(sk,4032);
                  memory :> bytes(word_sub stackpointer (word 43488),43488)])`;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> exists f_events.
          forall e pk sk pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          (!SEED. SEED < 2 EXP 256
                  ==> mld_matrix_terminates 6 5
                       (mld_keypair_rho 6 5 SEED) /\
                      mld_keypair_terminates_65 SEED) /\
          PAIRWISE nonoverlapping
           [(pk,1952); (sk,4032);
            (word_sub stackpointer (word 43488),43488)] /\
          ALLPAIRS nonoverlapping
           [(pk,1952); (sk,4032); (word_sub stackpointer (word 43488),43488)]
           [(word pc,libmldsa_size); (word(pc + got_memset),4);
            (word(pc + got_memcpy),4); (word(pc + got_randombytes),4);
             (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_keypair) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    ?SEED.
                      SEED < 2 EXP 256 /\
                      (C_RETURN s = word 0 \/
                       C_RETURN s = word 4294967293) /\
                      (C_RETURN s = word 0
                       ==> (!j. j < 1952
                                ==> read(memory :> bytes8
                                          (word_add pk (word j))) s =
                                    mld_keypair_pk_65 SEED j) /\
                           (!j. j < 4032
                                ==> read(memory :> bytes8
                                          (word_add sk (word j))) s =
                                    mld_keypair_sk_65 SEED j)) /\
                      (exists e2.
                        read events s = APPEND e2 e /\
                        e2 = f_events pk sk (C_RETURN s)
                             (mld_keypair_rho 6 5 SEED)
                             (mld_keypair_declass_65 SEED) mf mr pc
                             (word_sub stackpointer (word 43488))
                             returnaddress /\
                        memaccess_inbounds e2
                         [pk,1952; sk,4032;
                          word_sub stackpointer (word 43488),43488;
                          word(pc + got_memset),4; word(pc + got_memcpy),4;
                          word(pc + got_randombytes),4; ea,el;
                          word(pc + rodata_mld_KeccakF_RoundConstants),192;
                          word(pc + rodata_mld_zetas),1024]
                         [pk,1952; sk,4032;
                          word_sub stackpointer (word 43488),43488]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1952); memory :> bytes(sk,4032);
                  memory :> bytes(word_sub stackpointer (word 43488),43488)])`;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!mf mc mr ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev /\
     randombytes_safety_contract mr ea el ev
     ==> exists f_events.
          forall e pk sk pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          aligned 4 mr /\
          (!SEED. SEED < 2 EXP 256
                  ==> mld_matrix_terminates 6 5
                       (mld_keypair_rho 6 5 SEED) /\
                      mld_keypair_terminates_65 SEED) /\
          PAIRWISE nonoverlapping
           [(pk,1952); (sk,4032);
            (word_sub stackpointer (word 43488),43488)] /\
          ALLPAIRS nonoverlapping
           [(pk,1952); (sk,4032); (word_sub stackpointer (word 43488),43488)]
           [(word pc,libmldsa_size); (word(pc + got_memset),4);
            (word(pc + got_memcpy),4); (word(pc + got_randombytes),4);
             (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa65_keypair) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    ?SEED.
                      SEED < 2 EXP 256 /\
                      (C_RETURN s = word 0
                       ==> !j. j < 4032
                               ==> read(memory :> bytes8
                                         (word_add sk (word j))) s =
                                   mld_keypair_sk_65 SEED j) /\
                      (exists e2.
                        read events s = APPEND e2 e /\
                        e2 = f_events pk sk (C_RETURN s)
                             (mld_keypair_rho 6 5 SEED)
                             (mld_keypair_declass_65 SEED) mf mr pc
                             (word_sub stackpointer (word 43488))
                             returnaddress /\
                        memaccess_inbounds e2
                         [pk,1952; sk,4032;
                          word_sub stackpointer (word 43488),43488;
                          word(pc + got_memset),4; word(pc + got_memcpy),4;
                          word(pc + got_randombytes),4; ea,el;
                          word(pc + rodata_mld_KeccakF_RoundConstants),192;
                          word(pc + rodata_mld_zetas),1024]
                         [pk,1952; sk,4032;
                          word_sub stackpointer (word 43488),43488]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1952); memory :> bytes(sk,4032);
                  memory :> bytes(word_sub stackpointer (word 43488),43488)])`;;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
