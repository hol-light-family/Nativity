(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_exec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

(* Capture each memset result as one memory read. Later writes address
   disjoint parts of the same workspace. *)
let mldsa_verify44_fill_tac first jump offset len =
  let exec = MLDSA_VERIFY_INTERNAL_44_EXEC in
  let n = mk_small_numeral len and off = mk_small_numeral offset
  and state = mk_var("s" ^ string_of_int(jump+1),`:riscvstate`) in
  RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` jump THEN
  MLDSA_SIGNING_CALL_TAC exec "fill"
    [`read events s`;`pc:num`;`read A0 s`;`word 0:int32`;mk_comb(`word:num->int32`,n);`read RA s`]
    (jump+1) THEN
  SUBGOAL_THEN (vsubst [off,`off:num`;n,`n:num`;state,`s:riscvstate`]
    `read(memory :> bytes(word_add sp (word off),n)) s = 0`) ASSUME_TAC THENL
   [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let MLDSA_VERIFY_INTERNAL_44_WIPE_STMT =
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc sp. aligned 4096 (word pc:int32) /\ aligned 4 mf /\ aligned 16 sp /\
    nonoverlapping (word_add sp (word 32),0x5f80) (ea,el) /\
    nonoverlapping (word_add sp (word 32),0x5f80) (word pc,libmldsa_size)
    ==> ?delta. !e mc mr.
    ensures riscv
     (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
            (rv32im_mldsa_multilevel_O2_image pc mc (val mf) mr) /\
          read PC s = word(pc+0xb55c) /\ read SP s = sp /\
          read S9 s = word_add sp (word 0x5c3c) /\
          read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
     (\s. read PC s = word(pc+0xb6a4) /\
          ALL (\(off,n). read(memory :> bytes(word_add sp (word off),n)) s = 0)
            [(32,1024);(1056,1024);(2080,16384);(0x4820,1024);(0x4c20,4096);
             (0x5c60,64);(0x5ca0,768)] /\
          (!i. i<16 ==> read(memory :> bytes32(word_add sp (word(0x5c20+4*i)))) s = word 0) /\
          read events s = APPEND delta e /\
          memaccess_inbounds delta [word_add sp (word 32),0x5f80;ea,el;word(pc + got_memset),4]
                                   [word_add sp (word 32),0x5f80])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S1] ,,
      MAYCHANGE [memory :> bytes(word_add sp (word 32),0x5f80)])`;;

let MLDSA_VERIFY_INTERNAL_44_WIPE = assume_spec MLDSA_VERIFY_INTERNAL_44_WIPE_STMT;;
