(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The encapsulation of ML-KEM-768 (FIPS 203 Algorithm 20). This is the code *)
(* for mlkem768_enc from mlkem-native compiled by clang 21 with -O2 for      *)
(* RV32IM (see mlkem/riscv/README.md). It gets 32 random bytes with          *)
(* randombytes into a buffer on the stack, and returns -3 if that fails, and *)
(* otherwise encapsulates with them as the message with mlkem768_enc_derand. *)
(* The theorems are proved in enc_k3_proof.ml from the theorems of the       *)
(* proofs, as described in mlkem/riscv/lib/api_restate.ml.                   *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall ct ss pk ek mf mc mr ea el ev pc stackpointer returnaddress.
      memset_contract mf ea el ev /\
      memcpy_contract mc ea el ev /\
      randombytes_contract mr ea el ev /\
      aligned 4096 (word pc:int32) /\
      pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\
      aligned 4 returnaddress /\
      aligned 4 mf /\
      aligned 4 mc /\
      aligned 4 mr /\
      nonoverlapping (word 0,1) (word_sub stackpointer (word 19712),19712) /\
      LENGTH ek = 1184 /\
      nonoverlapping (pk,1184) (word pc,libmlkem_size) /\
      (forall i j.
           i < 3 /\ j < 3
           ==> mlkem_samplentt_terminates
               (APPEND (mlkem_slice 1152 32 ek) [word j; word i])) /\
      PAIRWISE nonoverlapping
      [ct,1088; ss,32; word_sub stackpointer (word 19712),19712] /\
      ALLPAIRS nonoverlapping
      [ct,1088; ss,32; word_sub stackpointer (word 19712),19712]
      [pk,1184; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf)
               (val mr)) /\
               read PC s = word(pc + mlkem768_enc) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [ct; ss; pk] s /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes (pk,1184)) s = num_of_bytelist ek)
          (\s.
               read PC s = returnaddress /\
               ((exists m.
                     LENGTH m = 32 /\
                     (mlkem_ek_check mlkem768 ek
                      ==> read (memory :> bytes (ss,32)) s =
                          num_of_bytelist
                          (FST (mlkem_encaps_internal mlkem768 ek m)) /\
                          read (memory :> bytes (ct,1088)) s =
                          num_of_bytelist
                          (SND (mlkem_encaps_internal mlkem768 ek m))) /\
                     C_RETURN s =
                     (if mlkem_ek_check mlkem768 ek
                      then word 0
                      else word 0xfffffffc)) \/
                C_RETURN s = word 0xfffffffd))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
           [memory :> bytes (ct,1088); memory :> bytes (ss,32);
            memory :> bytes (word_sub stackpointer (word 19712),19712)])`;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf mc mr ea el ev.
      memset_full_contract mf ea el ev /\
      memcpy_full_contract mc ea el ev /\
      randombytes_safety_contract mr ea el ev
      ==> (exists f_events.
               forall e ct ss pk ek pc stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   aligned 4 mc /\
                   aligned 4 mr /\
                   nonoverlapping (word 0,1)
                   (word_sub stackpointer (word 19712),19712) /\
                   LENGTH ek = 1184 /\
                   nonoverlapping (pk,1184) (word pc,libmlkem_size) /\
                   (forall i j.
                        i < 3 /\ j < 3
                        ==> mlkem_samplentt_terminates
                            (APPEND (mlkem_slice 1152 32 ek)
                            [word j; word i])) /\
                   PAIRWISE nonoverlapping
                   [ct,1088; ss,32;
                    word_sub stackpointer (word 19712),19712] /\
                   ALLPAIRS nonoverlapping
                   [ct,1088; ss,32; word_sub stackpointer (word 19712),19712]
                   [pk,1184; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(a,bs). bytes_loaded s a bs)
                            (rv32im_mlkem_multilevel_O2_image pc (val mc)
                             (val mf)
                            (val mr)) /\
                            read PC s = word(pc + mlkem768_enc) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [ct; ss; pk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read (memory :> bytes (pk,1184)) s =
                            num_of_bytelist ek /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events ct ss pk mf mc mr pc
                                 (word_sub stackpointer (word 19712))
                                 returnaddress
                                 ek
                                 (C_RETURN s) /\
                                 memaccess_inbounds e2
                                 [pk,1184; ct,1088; ss,32;
                                  word_sub stackpointer (word 19712),19712;
                                  word(pc + got_randombytes),4;
                                  word(pc + got_memset),4;
                                  word(pc + got_memcpy),4; ea,el;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  word(pc + rodata_mlk_zetas),256]
                                 [ct,1088; ss,32;
                                  word_sub stackpointer (word 19712),19712]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :> bytes (ct,1088); memory :> bytes (ss,32);
                         memory :>
                         bytes (word_sub stackpointer (word 19712),19712)]))`;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
