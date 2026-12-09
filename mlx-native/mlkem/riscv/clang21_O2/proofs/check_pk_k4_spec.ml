(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The modulus check of an ML-KEM-1024 encapsulation key (FIPS 203, Section  *)
(* 7.2). This is the code for mlkem1024_check_pk from mlkem-native compiled  *)
(* by clang 21 with -O2 for RV32IM (see mlkem/riscv/README.md). It returns 0 *)
(* if each 12-bit coefficient of the vector in the first 1536 bytes of the   *)
(* key is less than 3329, and -4 otherwise. The theorems are proved in       *)
(* check_pk_k4_proof.ml from the theorems of the proofs, as described in     *)
(* mlkem/riscv/lib/api_restate.ml.                                           *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall pk n mf ea el ev pc addr_memcpy addr_randombytes stackpointer returnaddress.
      memset_contract mf ea el ev /\
      aligned 4096 (word pc:int32) /\
      pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\
      aligned 4 returnaddress /\
      aligned 4 mf /\
      nonoverlapping (pk,1536) (word pc,libmlkem_size) /\
      ALLPAIRS nonoverlapping [word_sub stackpointer (word 3680),3680]
      [pk,1536; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf)
               addr_randombytes) /\
               read PC s = word(pc + mlkem1024_check_pk) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [pk] s /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (pk,1536)) s = n)
          (\s.
               read PC s = returnaddress /\
               C_RETURN s =
               (if forall i.
                       i < 1024
                       ==> (n DIV 2 EXP (12 * i)) MOD 2 EXP 12 < 3329
                then word 0
                else word 0xfffffffc))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
           [memory :> bytes (word_sub stackpointer (word 3680),3680)])`;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf ea el ev.
      memset_safety_contract mf ea el ev
      ==> (exists f_events.
               forall e pk pc addr_memcpy addr_randombytes stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   nonoverlapping (pk,1536) (word pc,libmlkem_size) /\
                   ALLPAIRS nonoverlapping
                   [word_sub stackpointer (word 3680),3680]
                   [pk,1536; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(addr,bs). bytes_loaded s addr bs)
                            (rv32im_mlkem_multilevel_O2_image pc addr_memcpy
                             (val mf)
                            addr_randombytes) /\
                            read PC s = word(pc + mlkem1024_check_pk) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [pk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events pk mf pc
                                 (word_sub stackpointer (word 3680))
                                 returnaddress /\
                                 memaccess_inbounds e2
                                 [pk,1536;
                                  word_sub stackpointer (word 3680),3680;
                                  word(pc + got_memset),4; ea,el]
                                 [word_sub stackpointer (word 3680),3680]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :>
                         bytes (word_sub stackpointer (word 3680),3680)]))`;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `forall mf ea el ev.
      memset_safety_contract mf ea el ev
      ==> (exists f_events.
               forall e pk n pc addr_memcpy addr_randombytes stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   nonoverlapping (pk,1536) (word pc,libmlkem_size) /\
                   ALLPAIRS nonoverlapping
                   [word_sub stackpointer (word 3680),3680]
                   [pk,1536; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(addr,bs). bytes_loaded s addr bs)
                            (rv32im_mlkem_multilevel_O2_image pc addr_memcpy
                             (val mf)
                            addr_randombytes) /\
                            read PC s = word(pc + mlkem1024_check_pk) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [pk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read (memory :> bytes (pk,1536)) s = n /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            C_RETURN s =
                            (if forall i.
                                    i < 1024
                                    ==> (n DIV 2 EXP (12 * i)) MOD 2 EXP 12 <
                                        3329
                             then word 0
                             else word 0xfffffffc) /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events pk mf pc
                                 (word_sub stackpointer (word 3680))
                                 returnaddress /\
                                 memaccess_inbounds e2
                                 [pk,1536;
                                  word_sub stackpointer (word 3680),3680;
                                  word(pc + got_memset),4; ea,el]
                                 [word_sub stackpointer (word 3680),3680]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :>
                         bytes (word_sub stackpointer (word 3680),3680)]))`;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
