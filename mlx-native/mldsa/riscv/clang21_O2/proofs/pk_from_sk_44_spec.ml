(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_public_spec.ml";;

let mldsa44_pk_from_sk_statements =
  mldsa_pk_from_sk_public_statements 4 4 2 `mld_polyeta_unpack_2` 96
    (layout "mldsa44_pk_from_sk") 30704;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT = let t,_,_=mldsa44_pk_from_sk_statements in t;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT = let _,t,_=mldsa44_pk_from_sk_statements in t;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT = let _,_,t=mldsa44_pk_from_sk_statements in t;;

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_run_44_spec.ml";;
needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds. The proof file derives    *)
(* them from those above (mldsa/riscv/lib/api_restate.ml).                   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> !pk sk skb pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          nonoverlapping (pk,1312) (word_sub stackpointer (word 30704),30704) /\
          ALLPAIRS nonoverlapping
           [(pk,1312); (word_sub stackpointer (word 30704),30704)]
           [(sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_pk_from_sk) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j))
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if mld_pk_from_sk_valid 4 4 2 mld_polyeta_unpack_2 96
                          skb
                     then word 0 else word 4294967289) /\
                    (!j. j < 1312
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             if mld_pk_from_sk_valid 4 4 2
                                  mld_polyeta_unpack_2 96 skb
                             then mld_pk_from_sk_pk 4 mld_polyeta_unpack_2 96
                                   skb j
                             else word 0))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1312);
                  memory :> bytes(word_sub stackpointer (word 30704),30704)])`;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e pk sk skb pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          nonoverlapping (pk,1312) (word_sub stackpointer (word 30704),30704) /\
          ALLPAIRS nonoverlapping
           [(pk,1312); (word_sub stackpointer (word 30704),30704)]
           [(sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_pk_from_sk) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    C_RETURN s =
                    (if mld_pk_from_sk_valid 4 4 2 mld_polyeta_unpack_2 96
                          skb
                     then word 0 else word 4294967289) /\
                    (!j. j < 1312
                         ==> read(memory :> bytes8(word_add pk (word j))) s =
                             if mld_pk_from_sk_valid 4 4 2
                                  mld_polyeta_unpack_2 96 skb
                             then mld_pk_from_sk_pk 4 mld_polyeta_unpack_2 96
                                   skb j
                             else word 0) /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events pk sk (mld_sk_rho skb)
                              (mld_pk_from_sk_valid 4 4 2 mld_polyeta_unpack_2
                                96 skb)
                              mf pc (word_sub stackpointer (word 30704))
                              returnaddress /\
                       memaccess_inbounds e2
                        [sk,2560; pk,1312;
                         word_sub stackpointer (word 30704),30704;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024]
                        [pk,1312; word_sub stackpointer (word 30704),30704]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1312);
                  memory :> bytes(word_sub stackpointer (word 30704),30704)])`;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `!mf mc (mr:int32) ea el ev.
     memset_full_contract mf ea el ev /\
     memcpy_full_contract mc ea el ev
     ==> exists f_events.
          forall e pk sk skb pc stackpointer returnaddress.
          aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
          aligned 16 stackpointer /\
          aligned 4 returnaddress /\ aligned 4 mf /\ aligned 4 mc /\
          mld_matrix_terminates 4 4 (mld_sk_rho skb) /\
          nonoverlapping (pk,1312) (word_sub stackpointer (word 30704),30704) /\
          ALLPAIRS nonoverlapping
           [(pk,1312); (word_sub stackpointer (word 30704),30704)]
           [(sk,2560); (word pc,libmldsa_size);
            (word(pc + got_memset),4); (word(pc + got_memcpy),4); (ea,el)]
          ==> ensures riscv
               (\s. ALL (\(a,bs). bytes_loaded s a bs)
                      (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf)
                        (val mr)) /\
                    read PC s = word (pc + mldsa44_pk_from_sk) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [pk; sk] s /\
                    read (memory :> bytes(ea,el)) s = ev /\
                    (!j. j < 2560
                         ==> read(memory :> bytes8(word_add sk (word j))) s =
                             skb j) /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                       read events s = APPEND e2 e /\
                       e2 = f_events pk sk (mld_sk_rho skb)
                              (mld_pk_from_sk_valid 4 4 2 mld_polyeta_unpack_2
                                96 skb)
                              mf pc (word_sub stackpointer (word 30704))
                              returnaddress /\
                       memaccess_inbounds e2
                        [sk,2560; pk,1312;
                         word_sub stackpointer (word 30704),30704;
                         word(pc + got_memset),4; word(pc + got_memcpy),4;
                         ea,el;
                         word(pc + rodata_mld_KeccakF_RoundConstants),192;
                         word(pc + rodata_mld_zetas),1024]
                        [pk,1312; word_sub stackpointer (word 30704),30704]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(pk,1312);
                  memory :> bytes(word_sub stackpointer (word 30704),30704)])`;;

let MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLDSA_NATIVE_PK_FROM_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
