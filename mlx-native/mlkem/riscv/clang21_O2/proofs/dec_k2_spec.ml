(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The decapsulation of ML-KEM-512 (FIPS 203 Algorithm 18, with the input    *)
(* check of Algorithm 21). This is the code for mlkem512_dec from            *)
(* mlkem-native compiled by clang 21 with -O2 for RV32IM (see                *)
(* mlkem/riscv/README.md). It checks the decapsulation key, and otherwise    *)
(* decapsulates the ciphertext, with the implicit rejection of FIPS 203. The *)
(* theorems are proved in dec_k2_proof.ml from the theorems of the proofs,   *)
(* as described in mlkem/riscv/lib/api_restate.ml.                           *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall ss ct sk dk c mf mc mr ea el ev pc stackpointer returnaddress.
      memset_contract mf ea el ev /\
      memcpy_contract mc ea el ev /\
      aligned 4096 (word pc:int32) /\
      pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\
      aligned 4 returnaddress /\
      aligned 4 mf /\
      aligned 4 mc /\
      LENGTH dk = 1632 /\
      LENGTH c = 768 /\
      (forall i j.
           i < 2 /\ j < 2
           ==> mlkem_samplentt_terminates
               (APPEND (mlkem_slice 1536 32 dk) [word j; word i])) /\
      nonoverlapping (ct,768) (word pc,libmlkem_size) /\
      nonoverlapping (sk,1632) (word pc,libmlkem_size) /\
      nonoverlapping (ss,32) (word_sub stackpointer (word 12656),12656) /\
      ALLPAIRS nonoverlapping
      [ss,32; word_sub stackpointer (word 12656),12656]
      [ct,768; sk,1632; word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
               read PC s = word(pc + mlkem512_dec) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [ss; ct; sk] s /\
               read (memory :> bytes (ct,768)) s = num_of_bytelist c /\
               read (memory :> bytes (sk,1632)) s = num_of_bytelist dk /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s.
               read PC s = returnaddress /\
               (mlkem_decaps_check mlkem512 dk c
                ==> read (memory :> bytes (ss,32)) s =
                    num_of_bytelist (mlkem_decaps_internal mlkem512 dk c)) /\
               C_RETURN s =
               (if mlkem_decaps_check mlkem512 dk c
                then word 0
                else word 0xfffffffb))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
           [memory :> bytes (ss,32);
            memory :> bytes (word_sub stackpointer (word 12656),12656)])`;;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf mc ea el ev.
      memset_full_contract mf ea el ev /\ memcpy_safety_contract mc ea el ev
      ==> (exists f_events.
               forall e ss ct sk dk pc mr stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   aligned 4 mc /\
                   LENGTH dk = 1632 /\
                   (forall i j.
                        i < 2 /\ j < 2
                        ==> mlkem_samplentt_terminates
                            (APPEND (mlkem_slice 1536 32 dk)
                            [word j; word i])) /\
                   nonoverlapping (ct,768) (word pc,libmlkem_size) /\
                   nonoverlapping (sk,1632) (word pc,libmlkem_size) /\
                   nonoverlapping (ss,32)
                   (word_sub stackpointer (word 12656),12656) /\
                   ALLPAIRS nonoverlapping
                   [ss,32; word_sub stackpointer (word 12656),12656]
                   [ct,768; sk,1632; word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(a,bs). bytes_loaded s a bs)
                            (rv32im_mlkem_multilevel_O2_image pc (val mc)
                             (val mf)
                            mr) /\
                            read PC s = word(pc + mlkem512_dec) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [ss; ct; sk] s /\
                            read (memory :> bytes (sk,1632)) s =
                            num_of_bytelist dk /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events ss ct sk mf mc pc
                                 (word_sub stackpointer (word 12656))
                                 returnaddress
                                 (mlkem_slice 768 800 dk)
                                 (mlkem_slice 1568 32 dk) /\
                                 memaccess_inbounds e2
                                 [ss,32; ct,768; sk,1632;
                                  word_sub stackpointer (word 12656),12656;
                                  word(pc + got_memset),4;
                                  word(pc + got_memcpy),4;
                                  word(pc + rodata_mlk_zetas),256;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  ea,el]
                                 [ss,32;
                                  word_sub stackpointer (word 12656),12656]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :> bytes (ss,32);
                         memory :>
                         bytes (word_sub stackpointer (word 12656),12656)]))`;;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
