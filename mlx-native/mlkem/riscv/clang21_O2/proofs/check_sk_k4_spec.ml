(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The hash check of an ML-KEM-1024 decapsulation key (FIPS 203, Section     *)
(* 7.3). This is the code for mlkem1024_check_sk from mlkem-native compiled  *)
(* by clang 21 with -O2 for RV32IM (see mlkem/riscv/README.md). It returns 0 *)
(* if the hash in the key is the SHA3-256 hash of the encapsulation key in   *)
(* it, and -5 otherwise. The theorems are proved in check_sk_k4_proof.ml     *)
(* from the theorems of the proofs, as described in                          *)
(* mlkem/riscv/lib/api_restate.ml.                                           *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall sk ek h mf ea el ev pc addr_memcpy addr_randombytes stackpointer returnaddress.
      memset_contract mf ea el ev /\
      aligned 4096 (word pc:int32) /\
      pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\
      aligned 4 returnaddress /\
      aligned 4 mf /\
      LENGTH ek = 1568 /\
      ALLPAIRS nonoverlapping [word_sub stackpointer (word 624),624]
      [sk,3168; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf)
               addr_randombytes) /\
               read PC s = word(pc + mlkem1024_check_sk) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [sk] s /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (word_add sk (word 1536),1568)) s =
               num_of_bytelist ek /\
               read (memory :> bytes (word_add sk (word 3104),32)) s = h)
          (\s.
               read PC s = returnaddress /\
               C_RETURN s =
               (if h = num_of_bytelist (sha3_256 ek)
                then word 0
                else word 0xfffffffb))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 624),624)])`;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf ea el ev.
      memset_full_contract mf ea el ev
      ==> (exists f_events.
               forall e sk pc addr_memcpy addr_randombytes stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   ALLPAIRS nonoverlapping
                   [word_sub stackpointer (word 624),624]
                   [sk,3168; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(addr,bs). bytes_loaded s addr bs)
                            (rv32im_mlkem_multilevel_O2_image pc addr_memcpy
                             (val mf)
                            addr_randombytes) /\
                            read PC s = word(pc + mlkem1024_check_sk) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [sk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events sk mf pc
                                 (word_sub stackpointer (word 624))
                                 returnaddress /\
                                 memaccess_inbounds e2
                                 [word_add sk (word 1536),1568;
                                  word_add sk (word 3104),32;
                                  word_sub stackpointer (word 624),624;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  word(pc + got_memset),4;
                                  ea,el]
                                 [word_sub stackpointer (word 624),624]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :>
                         bytes (word_sub stackpointer (word 624),624)]))`;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `forall mf ea el ev.
      memset_full_contract mf ea el ev
      ==> (exists f_events.
               forall e sk ek h pc addr_memcpy addr_randombytes stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   LENGTH ek = 1568 /\
                   ALLPAIRS nonoverlapping
                   [word_sub stackpointer (word 624),624]
                   [sk,3168; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(addr,bs). bytes_loaded s addr bs)
                            (rv32im_mlkem_multilevel_O2_image pc addr_memcpy
                             (val mf)
                            addr_randombytes) /\
                            read PC s = word(pc + mlkem1024_check_sk) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [sk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read
                            (memory :> bytes (word_add sk (word 1536),1568))
                            s =
                            num_of_bytelist ek /\
                            read
                            (memory :> bytes (word_add sk (word 3104),32))
                            s =
                            h /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            C_RETURN s =
                            (if h = num_of_bytelist (sha3_256 ek)
                             then word 0
                             else word 0xfffffffb) /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events sk mf pc
                                 (word_sub stackpointer (word 624))
                                 returnaddress /\
                                 memaccess_inbounds e2
                                 [word_add sk (word 1536),1568;
                                  word_add sk (word 3104),32;
                                  word_sub stackpointer (word 624),624;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  word(pc + got_memset),4;
                                  ea,el]
                                 [word_sub stackpointer (word 624),624]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :>
                         bytes (word_sub stackpointer (word 624),624)]))`;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
