(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_rej_uniform_spec.ml";;

(* Each slot starts with a 34-byte input. Only the 512 bytes at each
   output, and the stack, are writable. The program uses the four public
   SHAKE streams to select its stores and decide when to squeeze again. *)

let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
   ?f. !e (out:num->int32) seed (inp:num->byte list) pc mc mr sp ra.
     let depth = if aligned 32 sp then 3328 else 3344 in
     let frame = word_sub sp (word depth),depth in
     let inputs = MAP (\j. word_add seed (word(64*j)),34) [0;1;2;3] in
     let writes = [out 0,512; out 1,512; out 2,512; out 3,512; frame] in
     aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
     aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\
     (!j. j < 4 ==> aligned 2 (out j) /\ LENGTH(inp j) = 34 /\
                    mlkem_samplentt_terminates(inp j)) /\
     PAIRWISE nonoverlapping writes /\
     ALLPAIRS nonoverlapping writes (APPEND inputs [word pc,libmlkem_size; ea,el])
     ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs)
                (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
            read PC s = word(pc+mlkem_poly_rej_uniform_x4) /\
            read SP s = sp /\ read RA s = ra /\
            C_ARGUMENTS [out 0; out 1; out 2; out 3; seed] s /\
            (!j. j < 4 ==> read(memory :> bytes(word_add seed (word(64*j)),34)) s =
                           num_of_bytelist(inp j)) /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = ra /\
            (!j i. j < 4 /\ i < 256 ==>
              ival(read(memory :> bytes16(word_add (out j) (word(2*i)))) s) =
              mlkem_sample_ntt (inp j) i) /\
            (?e2. read events s = APPEND e2 e /\
                  e2 = f (out 0) (out 1) (out 2) (out 3) seed
                         (inp 0) (inp 1) (inp 2) (inp 3) pc sp ra /\
                  memaccess_inbounds e2
                    (APPEND inputs (APPEND writes
                       [word(pc+got_memset),4; ea,el;
                        word(pc+rodata_mlk_KeccakF_RoundConstants),192])) writes))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
        MAYCHANGE [memory :> bytes(out 0,512); memory :> bytes(out 1,512);
                   memory :> bytes(out 2,512); memory :> bytes(out 3,512);
                   memory :> bytes frame])`;;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_X4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_REJ_UNIFORM_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
