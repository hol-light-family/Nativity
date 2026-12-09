(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/poly_chknorm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_loop_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_poly.ml";;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc;;

(* The compiler rebuilds the sign mask from logical and arithmetic shifts.
   The same sequence selects the absolute value and tests the difference. *)
let MLDSA_RV32_CHKNORM_SIGN_MASK_STMT =
 `!v:int32. word_or (word_ushr v 31) (word_shl (word_ishr v 31) 1) =
             if ival v < &0 then word 4294967295 else word 0`;;

let MLDSA_RV32_CHKNORM_SIGN_MASK = assume_spec MLDSA_RV32_CHKNORM_SIGN_MASK_STMT;;

let MLDSA_RV32_CHKNORM_ABS_STMT =
 `!v:int32.
    word_xor v (word_and
      (word_or (word_ushr v 31) (word_shl (word_ishr v 31) 1))
      (word_xor v (word_sub (word 0) v))) = mld_ct_abs v`;;

let MLDSA_RV32_CHKNORM_ABS = assume_spec MLDSA_RV32_CHKNORM_ABS_STMT;;

let MLDSA_RV32_CHKNORM_OR_STMT =
 `!p q. word_or (if p then word 4294967295 else word 0)
                 (if q then word 4294967295 else word 0):int32 =
         if p \/ q then word 4294967295 else word 0`;;

let MLDSA_RV32_CHKNORM_OR = assume_spec MLDSA_RV32_CHKNORM_OR_STMT;;

let MLDSA_RV32_CHKNORM_NEXT_STMT =
 `!P i. (?j. j < i + 1 /\ P j) <=> (?j. j < i /\ P j) \/ P i`;;

let MLDSA_RV32_CHKNORM_NEXT = assume_spec MLDSA_RV32_CHKNORM_NEXT_STMT;;

(* The event recorder prepends each event, including the final untaken branch. *)
let rv32_poly_chknorm_clang21_O2_loop_events = new_definition
 `rv32_poly_chknorm_clang21_O2_loop_events (a:int32) pc i =
    [EventJump(word(pc + 84),word(if i + 1 < 256 then pc + 12 else pc + 88),
               (i + 1 < 256));
     EventLoad(word_add a (word(4 * i)),4)]`;;

let rv32_poly_chknorm_clang21_O2_events = new_definition
 `rv32_poly_chknorm_clang21_O2_events a pc returnaddress =
    CONS (EventJump(word(pc + 88),returnaddress,T))
         (ENUMERATEL 256 (rv32_poly_chknorm_clang21_O2_loop_events a pc))`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_LOOP_INBOUNDS_STMT =
 `!n a pc. n <= 256 ==>
     memaccess_inbounds (ENUMERATEL n (rv32_poly_chknorm_clang21_O2_loop_events a pc))
                        [a,1024] []`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_LOOP_INBOUNDS = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_LOOP_INBOUNDS_STMT;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `?f_events. !e a b x pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j) /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               read A0 s = mld_poly_chknorm x b /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] []))
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!a b x pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               (!j. j < 256 ==> read (memory :> bytes32
                     (word_add a (word (4 * j)))) s = x j))
          (\s. read PC s = returnaddress /\
               read A0 s = mld_poly_chknorm x b)
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_SAFE_STMT =
 `?f_events. !e a b pc returnaddress.
     aligned 4 a /\ aligned 4 returnaddress
     ==> ensures riscv
          (\s. aligned_bytes_loaded s (word pc)
                 rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc /\
               read PC s = word pc /\ read RA s = returnaddress /\
               C_ARGUMENTS [a;b] s /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events a pc returnaddress /\
                     memaccess_inbounds e2 [a,1024] []))
          (MAYCHANGE [PC; A0; A2; A3; A4; A5; A6; A7] ,, MAYCHANGE [events])`;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_SUBROUTINE_SAFE_STMT;;
