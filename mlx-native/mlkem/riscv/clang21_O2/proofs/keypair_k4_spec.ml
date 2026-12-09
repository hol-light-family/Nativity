(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The key generation of ML-KEM-1024 (FIPS 203 Algorithm 19). This is the    *)
(* code for mlkem1024_keypair from mlkem-native compiled by clang 21 with    *)
(* -O2 for RV32IM (see mlkem/riscv/README.md). It gets 64 random bytes with  *)
(* randombytes into a buffer on the stack, and returns -3 if that fails, and *)
(* otherwise generates the keys from them with mlkem1024_keypair_derand. In  *)
(* both cases it zeroes the buffer. The theorems are proved in               *)
(* keypair_k4_proof.ml from the theorems of the proofs, as described in      *)
(* mlkem/riscv/lib/api_restate.ml.                                           *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `forall pk sk mf mc mr ea el ev pc stackpointer returnaddress.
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
      (forall d.
           LENGTH d = 32
           ==> (forall i j.
                    i < 4 /\ j < 4
                    ==> mlkem_samplentt_terminates
                        (APPEND (FST (mlkem_g (APPEND d [word 4])))
                        [word j; word i]))) /\
      nonoverlapping (word 0,1) (word_sub stackpointer (word 19040),19040) /\
      PAIRWISE nonoverlapping
      [pk,1568; sk,3168; word_sub stackpointer (word 19040),19040] /\
      ALLPAIRS nonoverlapping
      [pk,1568; sk,3168; word_sub stackpointer (word 19040),19040]
      [word pc,libmlkem_size; ea,el]
      ==> ensures riscv
          (\s.
               ALL (\(a,bs). bytes_loaded s a bs)
               (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf)
               (val mr)) /\
               read PC s = word(pc + mlkem1024_keypair) /\
               read SP s = stackpointer /\
               read RA s = returnaddress /\
               C_ARGUMENTS [pk; sk] s /\
               read (memory :> bytes (ea,el)) s = ev)
          (\s.
               read PC s = returnaddress /\
               (C_RETURN s = word 0 /\
                (exists d z.
                     LENGTH d = 32 /\
                     LENGTH z = 32 /\
                     read (memory :> bytes (pk,1568)) s =
                     num_of_bytelist
                     (FST (mlkem_keygen_internal mlkem1024 d z)) /\
                     read (memory :> bytes (sk,3168)) s =
                     num_of_bytelist
                     (SND (mlkem_keygen_internal mlkem1024 d z))) \/
                C_RETURN s = word 0xfffffffd))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
           [memory :> bytes (pk,1568); memory :> bytes (sk,3168);
            memory :> bytes (word_sub stackpointer (word 19040),19040)])`;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
 `forall mf mc mr ea el ev.
      memset_full_contract mf ea el ev /\
      memcpy_full_contract mc ea el ev /\
      randombytes_safety_contract mr ea el ev
      ==> (exists f_events.
               forall e pk sk pc stackpointer returnaddress.
                   aligned 4096 (word pc:int32) /\
                   pc + libmlkem_size <= 2 EXP 32 /\
                   aligned 16 stackpointer /\
                   aligned 4 returnaddress /\
                   aligned 4 mf /\
                   aligned 4 mc /\
                   aligned 4 mr /\
                   (forall d.
                        LENGTH d = 32
                        ==> (forall i j.
                                 i < 4 /\ j < 4
                                 ==> mlkem_samplentt_terminates
                                     (APPEND
                                      (FST (mlkem_g (APPEND d [word 4])))
                                     [word j; word i]))) /\
                   nonoverlapping (word 0,1)
                   (word_sub stackpointer (word 19040),19040) /\
                   PAIRWISE nonoverlapping
                   [pk,1568; sk,3168;
                    word_sub stackpointer (word 19040),19040] /\
                   ALLPAIRS nonoverlapping
                   [pk,1568; sk,3168;
                    word_sub stackpointer (word 19040),19040]
                   [word pc,libmlkem_size; ea,el]
                   ==> ensures riscv
                       (\s.
                            ALL (\(a,bs). bytes_loaded s a bs)
                            (rv32im_mlkem_multilevel_O2_image pc (val mc)
                             (val mf)
                            (val mr)) /\
                            read PC s = word(pc + mlkem1024_keypair) /\
                            read SP s = stackpointer /\
                            read RA s = returnaddress /\
                            C_ARGUMENTS [pk; sk] s /\
                            read (memory :> bytes (ea,el)) s = ev /\
                            read events s = e)
                       (\s.
                            read PC s = returnaddress /\
                            (exists e2.
                                 read events s = APPEND e2 e /\
                                 e2 =
                                 f_events pk sk mf mc mr pc
                                 (word_sub stackpointer (word 19040))
                                 returnaddress
                                 (C_RETURN s)
                                 (read
                                  (memory :>
                                   bytes (word_add pk (word 1536),32))
                                 s) /\
                                 memaccess_inbounds e2
                                 [pk,1568; sk,3168;
                                  word_sub stackpointer (word 19040),19040;
                                  word(pc + got_randombytes),4;
                                  word(pc + got_memset),4;
                                  word(pc + got_memcpy),4; ea,el;
                                  word(pc + rodata_mlk_KeccakF_RoundConstants),192;
                                  word(pc + rodata_mlk_zetas),256]
                                 [pk,1568; sk,3168;
                                  word_sub stackpointer (word 19040),19040]))
                       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                        MAYCHANGE
                        [memory :> bytes (pk,1568);
                         memory :> bytes (sk,3168);
                         memory :>
                         bytes (word_sub stackpointer (word 19040),19040)]))`;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
