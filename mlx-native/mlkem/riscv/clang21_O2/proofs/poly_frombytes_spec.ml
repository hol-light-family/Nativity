(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/poly_frombytes.ml";;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE rv32im_mlkem_multilevel_O2_mlkem_poly_frombytes_mc;;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
  `!r a n pc returnaddress.
        aligned 2 r /\ aligned 4 returnaddress /\
        ALL (nonoverlapping (r,512)) [(word pc,72); (a,384)]
        ==> ensures riscv
             (\s. aligned_bytes_loaded s (word pc)
                    rv32im_mlkem_multilevel_O2_mlkem_poly_frombytes_mc /\
                  read PC s = word pc /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  read (memory :> bytes(a,384)) s = n)
             (\s. read PC s = returnaddress /\
                  !i. i < 256
                      ==> read(memory :> bytes16(word_add r (word(2 * i)))) s =
                          word((n DIV 2 EXP (12 * i)) MOD 2 EXP 12))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(r,512)])`;;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "riscv/proofs/consttime.ml";;

let mlkem_native_poly_frombytes_signature =
  ([("r", "int16_t[static 256]", "false");
    ("a", "uint8_t[static 384]", "true")],
   "void",
   [("a", "384", 1)],
   [("r", "256", 2)],
   []);;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_SAFE_STMT,_ =
  mk_safety_spec ~keep_maychanges:true mlkem_native_poly_frombytes_signature
    MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_CORRECT MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_EXEC;;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

(* ------------------------------------------------------------------------- *)
(* Combined correctness, constant-time and memory safety proof, as for       *)
(* mlkem_poly_reduce.                                                        *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL_STMT =
  `exists f_events.
       forall e r a n pc returnaddress.
           aligned 2 r /\ aligned 4 returnaddress /\
           ALL (nonoverlapping (r,512)) [word pc,72; a,384]
           ==> ensures riscv
               (\s. aligned_bytes_loaded s (word pc)
                      rv32im_mlkem_multilevel_O2_mlkem_poly_frombytes_mc /\
                    read PC s = word pc /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [r; a] s /\
                    read (memory :> bytes(a,384)) s = n /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (!i. i < 256
                         ==> read(memory :> bytes16
                                   (word_add r (word(2 * i)))) s =
                             word((n DIV 2 EXP (12 * i)) MOD 2 EXP 12)) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events a r pc returnaddress /\
                         memaccess_inbounds e2 [a,384; r,512] [r,512]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes (r,512)])`;;

let MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_FROMBYTES_CLANG21_O2_SUBROUTINE_FULL_STMT;;
