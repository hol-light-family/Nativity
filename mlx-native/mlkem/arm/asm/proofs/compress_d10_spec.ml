(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* The contracts of mlkem_compress_d10 that the proofs of the callers in   *)
(* the image of the ML-KEM API in assembly use: the correctness theorem of *)
(* mlkem/arm/asm/kernels/proofs/mlkem_compress_d10.ml, and the safety      *)
(* theorem of that file with the frame of the correctness theorem. They    *)
(* are stated about the code of that file, mlkem_compress_d10_mc, which is *)
(* also in the image, where ARM_SUBROUTINE_SIM_TAC uses them for it (see   *)
(* mlkem/arm/asm/README.md). The proof file loads the standalone proof,    *)
(* which proves the first, and makes the second from its safety theorem.   *)
(* ======================================================================= *)

needs "lib/arm/relative.ml";;
needs "common/mlkem_mldsa.ml";;
needs "lib/arm/mlkem_bytes.ml";;

let mlkem_compress_d10_mc = define_from_elf
 "mlkem_compress_d10_mc" "mlkem/arm/asm/kernels/mlkem_compress_d10.o";;

let MLKEM_COMPRESS_D10_SUBROUTINE_CORRECT_STMT =
 `!r a x pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALLPAIRS nonoverlapping
         [(r,320); (word_sub stackpointer (word 64),64)]
         [(word pc,0x268); (a,512)] /\
        nonoverlapping (r,320) (word_sub stackpointer (word 64),64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) mlkem_compress_d10_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  !i. i < 256
                      ==> read(memory :> bytes16(word_add a (word(2 * i)))) s =
                          x i)
             (\s. read PC s = returnaddress /\
                  ((!i. i < 256 ==> val(x i) < 3329)
                   ==> read(memory :> bytes(r,320)) s =
                       nsum {i | i < 256}
                            (\i. ((2048 * val(x i) + 3329) DIV 6658) MOD 1024 *
                                 2 EXP (10 * i))))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(r,320);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let MLKEM_COMPRESS_D10_SUBROUTINE_CORRECT =
  assume_spec MLKEM_COMPRESS_D10_SUBROUTINE_CORRECT_STMT;;

needs "arm/proofs/consttime.ml";;
needs "mlkem/arm/asm/kernels/proofs/signatures.ml";;

let MLKEM_COMPRESS_D10_SUBROUTINE_SAFE_FRAMED_STMT =
 `exists f_events.
       forall e r a pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALLPAIRS nonoverlapping
            [(r,320); (word_sub stackpointer (word 64),64)]
            [(word pc,0x268); (a,512)] /\
           nonoverlapping (r,320) (word_sub stackpointer (word 64),64)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) mlkem_compress_d10_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [r; a] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    exists e2.
                        read events s = APPEND e2 e /\
                        e2 = f_events a r pc (word_sub stackpointer (word 64))
                                      returnaddress /\
                        memaccess_inbounds e2
                         [a,512; r,320; word_sub stackpointer (word 64),64]
                         [r,320; word_sub stackpointer (word 64),64])
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(r,320);
                       memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let MLKEM_COMPRESS_D10_SUBROUTINE_SAFE_FRAMED =
  assume_spec MLKEM_COMPRESS_D10_SUBROUTINE_SAFE_FRAMED_STMT;;
