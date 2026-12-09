(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/poly_shiftl.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_poly.ml";;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_mc;;

(* The event recorder prepends each event, including the final untaken branch. *)
let rv32_poly_shiftl_clang21_O2_loop_events = new_definition
 `rv32_poly_shiftl_clang21_O2_loop_events (a:int32) pc i =
    [EventJump(word(pc + 20),word(if i + 1 < 256 then pc + 4 else pc + 24),
               (i + 1 < 256));
     EventStore(word_add a (word(4 * i)),4);
     EventLoad(word_add a (word(4 * i)),4)]`;;

let rv32_poly_shiftl_clang21_O2_events = new_definition
 `rv32_poly_shiftl_clang21_O2_events a pc returnaddress =
    CONS (EventJump(word(pc + 24),returnaddress,T))
         (ENUMERATEL 256 (rv32_poly_shiftl_clang21_O2_loop_events a pc))`;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_LOOP_INBOUNDS_STMT =
 `!n a pc. n <= 256 ==>
     memaccess_inbounds (ENUMERATEL n (rv32_poly_shiftl_clang21_O2_loop_events a pc))
                        [a,1024] [a,1024]`;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_LOOP_INBOUNDS = assume_spec MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_LOOP_INBOUNDS_STMT;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `?f_events. !e a x pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress /\
     nonoverlapping (a,1024) (word pc,28)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j) /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = mld_poly_shiftl x j) /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] [a,1024]))
          (MAYCHANGE [PC; A0; A1; A2] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!a x pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress /\
     nonoverlapping (a,1024) (word pc,28)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j))
          (\s. read PC s = returnaddress /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = mld_poly_shiftl x j))
          (MAYCHANGE [PC; A0; A1; A2] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress /\
     nonoverlapping (a,1024) (word pc,28)
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] [a,1024]))
          (MAYCHANGE [PC; A0; A1; A2] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
