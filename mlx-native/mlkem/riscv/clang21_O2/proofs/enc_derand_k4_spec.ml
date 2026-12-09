(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The encapsulation of ML-KEM-1024 (FIPS 203 Algorithm 17, with the input   *)
(* check of Algorithm 20). This is the code for mlkem1024_enc_derand from    *)
(* mlkem-native compiled by clang 21 with -O2 for RV32IM (see                *)
(* mlkem/riscv/README.md). It returns -4 if the encapsulation key fails the  *)
(* check, and otherwise encapsulates the 32-byte message at coins. The       *)
(* theorems are proved in enc_derand_k4_proof.ml from the theorems of the    *)
(* proofs, as described in mlkem/riscv/lib/api_restate.ml.                   *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall ct ss pk coins ek m mf mc (mr:int32) ea el ev
         pc stackpointer returnaddress.
      memset_contract mf ea el ev /\
      memcpy_contract mc ea el ev /\
      aligned 4096 (word pc:int32) /\
      pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\
      aligned 4 returnaddress /\
      aligned 4 mf /\
      aligned 4 mc /\
      nonoverlapping (word 0,1) (word_sub stackpointer (word 26096),26096) /\
      LENGTH ek = 1568 /\
      LENGTH m = 32 /\
      nonoverlapping (pk,1568) (word pc,libmlkem_size) /\
      (forall i j.
           i < 4 /\ j < 4
           ==> mlkem_samplentt_terminates
               (APPEND (mlkem_slice 1536 32 ek) [word j; word i])) /\
      PAIRWISE nonoverlapping
      [ct,1568; ss,32; word_sub stackpointer (word 26096),26096] /\
      ALLPAIRS nonoverlapping
      [ct,1568; ss,32; word_sub stackpointer (word 26096),26096]
      [pk,1568; coins,32; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf)
               (val mr)) /\
               read PC s = word(pc + mlkem1024_enc_derand) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [ct; ss; pk; coins] s /\
               read (memory :> bytes (pk,1568)) s = num_of_bytelist ek /\
               read (memory :> bytes (coins,32)) s = num_of_bytelist m /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s.
               read PC s = returnaddress /\
               (mlkem_ek_check mlkem1024 ek
                ==> read (memory :> bytes (ss,32)) s =
                    num_of_bytelist
                    (FST (mlkem_encaps_internal mlkem1024 ek m)) /\
                    read (memory :> bytes (ct,1568)) s =
                    num_of_bytelist
                    (SND (mlkem_encaps_internal mlkem1024 ek m))) /\
               C_RETURN s =
               (if mlkem_ek_check mlkem1024 ek
                then word 0
                else word 0xfffffffc))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
           [memory :> bytes (ct,1568); memory :> bytes (ss,32);
            memory :> bytes (word_sub stackpointer (word 26096),26096)])`;;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf mc (mr:int32) ea el ev.
      memset_full_contract mf ea el ev /\ memcpy_safety_contract mc ea el ev
      ==> (exists f_events.
               forall e ct ss pk coins ek pc stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   aligned 4 mc /\
                   nonoverlapping (word 0,1)
                   (word_sub stackpointer (word 26096),26096) /\
                   LENGTH ek = 1568 /\
                   nonoverlapping (pk,1568) (word pc,libmlkem_size) /\
                   (forall i j.
                        i < 4 /\ j < 4
                        ==> mlkem_samplentt_terminates
                            (APPEND (mlkem_slice 1536 32 ek)
                            [word j; word i])) /\
                   PAIRWISE nonoverlapping
                   [ct,1568; ss,32;
                    word_sub stackpointer (word 26096),26096] /\
                   ALLPAIRS nonoverlapping
                   [ct,1568; ss,32; word_sub stackpointer (word 26096),26096]
                   [pk,1568; coins,32; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(a,bs). bytes_loaded s a bs)
                            (rv32im_mlkem_multilevel_O2_image pc (val mc)
                             (val mf)
                            (val mr)) /\
                            read PC s = word(pc + mlkem1024_enc_derand) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [ct; ss; pk; coins] s /\
                            read (memory :> bytes (pk,1568)) s =
                            num_of_bytelist ek /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            C_RETURN s =
                            (if mlkem_ek_check mlkem1024 ek
                             then word 0
                             else word 0xfffffffc) /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events ct ss pk coins mf mc pc
                                 (word_sub stackpointer (word 26096))
                                 returnaddress
                                 ek /\
                                 memaccess_inbounds e2
                                 [pk,1568; coins,32; ct,1568; ss,32;
                                  word_sub stackpointer (word 26096),26096;
                                  word(pc + got_memset),4;
                                  word(pc + got_memcpy),4;
                                  ea,el;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  word(pc + rodata_mlk_zetas),256]
                                 [ct,1568; ss,32;
                                  word_sub stackpointer (word 26096),26096]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :> bytes (ct,1568); memory :> bytes (ss,32);
                         memory :>
                         bytes (word_sub stackpointer (word 26096),26096)]))`;;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
