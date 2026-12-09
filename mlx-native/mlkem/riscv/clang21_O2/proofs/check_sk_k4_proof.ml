(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/check_sk_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;
needs "mlkem/riscv/clang21_O2/check_sk_k4.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_sk.ml";;
needs "mlkem/riscv/lib/api_restate.ml";;

(* The theorems in the form of the proofs, with the contracts of the C
   library functions before the other variables (see
   mlkem/riscv/lib/api_restate.ml), and the theorems of the spec file
   from them. *)

let MLKEM1024_CHECK_SK_CORRECT_IMPORT_STMT =
 `!mf ea el ev.
    memset_contract mf ea el ev ==>
    !sk (ek:byte list) h pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      LENGTH ek = 1568 /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 624),624)]
        [(sk,3168); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
               read PC s = word(pc + mlkem1024_check_sk) /\
               read SP s = stackpointer /\ read RA s = returnaddress /\ C_ARGUMENTS [sk] s /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(word_add sk (word 1536),1568)) s = num_of_bytelist ek /\
               read (memory :> bytes(word_add sk (word 3104),32)) s = h)
          (\s. read PC s = returnaddress /\
               C_RETURN s = (if h = num_of_bytelist(sha3_256 ek) then word 0 else word 0xfffffffb))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 624),624)])`;;

let MLKEM1024_CHECK_SK_FULL_IMPORT_STMT =
 `!mf ea el ev.
    memset_full_contract mf ea el ev ==>
    ?f_events. !e sk (ek:byte list) h pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      LENGTH ek = 1568 /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 624),624)]
        [(sk,3168); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
               read PC s = word(pc + mlkem1024_check_sk) /\
               read SP s = stackpointer /\ read RA s = returnaddress /\ C_ARGUMENTS [sk] s /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(word_add sk (word 1536),1568)) s = num_of_bytelist ek /\
               read (memory :> bytes(word_add sk (word 3104),32)) s = h /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               C_RETURN s = (if h = num_of_bytelist(sha3_256 ek) then word 0 else word 0xfffffffb) /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events sk mf pc (word_sub stackpointer (word 624)) returnaddress /\
                     memaccess_inbounds e2
                       [word_add sk (word 1536),1568; word_add sk (word 3104),32;
                        word_sub stackpointer (word 624),624;
                        word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                       [word_sub stackpointer (word 624),624]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 624),624)])`;;

let MLKEM1024_CHECK_SK_SAFE_IMPORT_STMT =
 `!mf ea el ev.
    memset_full_contract mf ea el ev ==>
    ?f_events. !e sk pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 624),624)]
        [(sk,3168); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
               read PC s = word(pc + mlkem1024_check_sk) /\
               read SP s = stackpointer /\ read RA s = returnaddress /\ C_ARGUMENTS [sk] s /\
               read (memory :> bytes(ea,el)) s = ev /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (?e2. read events s = APPEND e2 e /\
                     e2 = f_events sk mf pc (word_sub stackpointer (word 624)) returnaddress /\
                     memaccess_inbounds e2
                       [word_add sk (word 1536),1568; word_add sk (word 3104),32;
                        word_sub stackpointer (word 624),624;
                        word(pc + rodata_mlk_KeccakF_RoundConstants),192; word(pc + got_memset),4; ea,el]
                       [word_sub stackpointer (word 624),624]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 624),624)])`;;

let CHECKSK_K4_EXEC = CHECKSK_EXEC_RULE 4
  rv32im_mlkem_multilevel_O2_mlkem1024_check_sk_mc;;
let CHECKSK_K4_COMPARE = CHECKSK_COMPARE_RULE CHECKSK_K4_EXEC (checksk_loop_start 4);;

let MLKEM1024_CHECK_SK_CORRECT_IMPORT = prove
 (MLKEM1024_CHECK_SK_CORRECT_IMPORT_STMT,
  CHECKSK_CORRECT_TAC 4 CHECKSK_K4_EXEC CHECKSK_K4_COMPARE);;

let MLKEM1024_CHECK_SK_FULL_IMPORT = prove
 (MLKEM1024_CHECK_SK_FULL_IMPORT_STMT,
  CHECKSK_FULL_TAC 4 CHECKSK_K4_EXEC CHECKSK_K4_COMPARE);;

let MLKEM1024_CHECK_SK_SAFE_IMPORT = prove
 (MLKEM1024_CHECK_SK_SAFE_IMPORT_STMT,
  CHECKSK_SAFE_TAC 4 MLKEM1024_CHECK_SK_FULL_IMPORT);;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RV32_API_CORRECT_TAC MLKEM1024_CHECK_SK_CORRECT_IMPORT);;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_API_SAFE_TAC MLKEM1024_CHECK_SK_SAFE_IMPORT);;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_API_SAFE_TAC MLKEM1024_CHECK_SK_FULL_IMPORT);;
