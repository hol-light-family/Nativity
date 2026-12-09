(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/check_pk_k3_spec.ml";;
needs "lib/riscv/relative.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/check_pk_k3.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_reduce_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k3_spec.ml";;
needs "mlkem/riscv/lib/api_restate.ml";;

(* The theorems in the form of the proofs, with the contracts of the C
   library functions before the other variables (see
   mlkem/riscv/lib/api_restate.ml), and the theorems of the spec file
   from them. *)

let MLKEM768_CHECK_PK_CORRECT_IMPORT_STMT =
 `!mf ea el ev.
    memset_contract mf ea el ev ==>
    !pk n pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      nonoverlapping (pk,1152) (word pc,libmlkem_size) /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 2784),2784)]
        [(pk,1152); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
             read PC s = word(pc + mlkem768_check_pk) /\ read SP s = stackpointer /\
             read RA s = returnaddress /\ C_ARGUMENTS [pk] s /\
             read (memory :> bytes(ea,el)) s = ev /\
             read (memory :> bytes(pk,1152)) s = n)
          (\s. read PC s = returnaddress /\
             C_RETURN s = (if !i. i < 768 ==> (n DIV 2 EXP (12 * i)) MOD 2 EXP 12 < 3329
                           then word 0 else word 0xfffffffc))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2784),2784)])`;;

let MLKEM768_CHECK_PK_SAFE_IMPORT_STMT =
 `!mf ea el ev.
    memset_safety_contract mf ea el ev ==>
    ?f_events. !e pk pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      nonoverlapping (pk,1152) (word pc,libmlkem_size) /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 2784),2784)]
        [(pk,1152); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
             read PC s = word(pc + mlkem768_check_pk) /\ read SP s = stackpointer /\
             read RA s = returnaddress /\ C_ARGUMENTS [pk] s /\
             read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
          (\s. read PC s = returnaddress /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = f_events pk mf pc (word_sub stackpointer (word 2784)) returnaddress /\
                   memaccess_inbounds e2
                    [pk,1152; word_sub stackpointer (word 2784),2784; word(pc+got_memset),4; ea,el]
                    [word_sub stackpointer (word 2784),2784]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2784),2784)])`;;

let MLKEM768_CHECK_PK_FULL_IMPORT_STMT =
 `!mf ea el ev.
    memset_safety_contract mf ea el ev ==>
    ?f_events. !e pk n pc addr_memcpy addr_randombytes stackpointer returnaddress.
      aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 mf /\
      nonoverlapping (pk,1152) (word pc,libmlkem_size) /\
      ALLPAIRS nonoverlapping [(word_sub stackpointer (word 2784),2784)]
        [(pk,1152); (word pc,libmlkem_size); (ea,el)]
      ==> ensures riscv
          (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                 (rv32im_mlkem_multilevel_O2_image pc addr_memcpy (val mf) addr_randombytes) /\
             read PC s = word(pc + mlkem768_check_pk) /\ read SP s = stackpointer /\
             read RA s = returnaddress /\ C_ARGUMENTS [pk] s /\
             read (memory :> bytes(ea,el)) s = ev /\
             read (memory :> bytes(pk,1152)) s = n /\ read events s = e)
          (\s. read PC s = returnaddress /\
             C_RETURN s = (if !i. i < 768 ==> (n DIV 2 EXP (12 * i)) MOD 2 EXP 12 < 3329
                           then word 0 else word 0xfffffffc) /\
             (?e2. read events s = APPEND e2 e /\
                   e2 = f_events pk mf pc (word_sub stackpointer (word 2784)) returnaddress /\
                   memaccess_inbounds e2
                    [pk,1152; word_sub stackpointer (word 2784),2784; word(pc+got_memset),4; ea,el]
                    [word_sub stackpointer (word 2784),2784]))
          (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2784),2784)])`;;

let CHECKPK_K3_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1
  (layout "load1") rv32im_mlkem_multilevel_O2_mlkem768_check_pk_mc
  (layout_range "mlkem768_check_pk");;

let CHECKPK_K3_COMPARE = CHECKPK_COMPARE_RULE CHECKPK_K3_EXEC (checkpk_loop_start 3);;

let MLKEM768_CHECK_PK_CORRECT_IMPORT = prove
 (MLKEM768_CHECK_PK_CORRECT_IMPORT_STMT,
  CHECKPK_CORRECT_TAC 3 CHECKPK_K3_EXEC CHECKPK_K3_COMPARE
    MLKEM_NATIVE_POLYVEC_FROMBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
    MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT
    MLKEM_NATIVE_POLYVEC_TOBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT);;

let MLKEM768_CHECK_PK_FULL_IMPORT = prove
 (MLKEM768_CHECK_PK_FULL_IMPORT_STMT,
  CHECKPK_FULL_TAC 3 CHECKPK_K3_EXEC CHECKPK_K3_COMPARE
    MLKEM_NATIVE_POLYVEC_FROMBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLKEM_NATIVE_POLYVEC_TOBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLKEM768_CHECK_PK_SAFE_IMPORT = prove
 (MLKEM768_CHECK_PK_SAFE_IMPORT_STMT,
  MAP_EVERY X_GEN_TAC [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] THEN
  DISCH_THEN(fun th -> RISCV_SAFE_OF_FULL_TAC (MATCH_MP
    (SPECL [`mf:int32`; `ea:int32`; `el:num`; `ev:num`] MLKEM768_CHECK_PK_FULL_IMPORT) th)));;

let MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  RV32_API_CORRECT_TAC MLKEM768_CHECK_PK_CORRECT_IMPORT);;

let MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  RV32_API_SAFE_TAC MLKEM768_CHECK_PK_SAFE_IMPORT);;

let MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  RV32_API_SAFE_TAC MLKEM768_CHECK_PK_FULL_IMPORT);;
