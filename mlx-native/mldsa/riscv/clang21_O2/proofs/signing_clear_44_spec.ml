(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_calls_spec.ml";;

let MLDSA_SIGN44_CLEAR_EXEC =
  MLDSA_SIGNING_EXEC "signature_44_clear" (0xaa58,0xab54);;

(* restore is the entry SP minus 2032. The saved registers occupy the
   last 52 bytes below the entry SP. work is the aligned local SP.
   The status in S10 survives all five imported memset calls. *)
let mldsa_signing_clear_stmt entry statusreg l k =
 let n=mk_small_numeral in
 let kbytes=1024*k and lbytes=1024*l and matbytes=1024*k*l in
 let vec=32+2*kbytes and mat=32+2*kbytes+lbytes in
 let seeds=mat+matbytes in
 vsubst[n entry,`entry:num`;statusreg,`statusreg:(riscvstate,int32)component`;
   n kbytes,`kbytes:num`;n lbytes,`lbytes:num`;n matbytes,`matbytes:num`;n(32+kbytes),`second:num`;
   n vec,`third:num`;n mat,`matrixoff:num`;n seeds,`seedoff:num`;n(seeds+256-32),`total:num`]
 `!mf ea el ev. memset_full_contract mf ea el ev ==>
   !pc work restore ra.
    aligned 4 (word pc:int32) /\ aligned 4 mf /\ aligned 4 ra /\ aligned 16 work /\ aligned 4 restore /\
    ALL (nonoverlapping (word_add work (word 32),total))
        [word_add restore (word 1980),52;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e status (saved:num->int32).
      ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+entry) /\ read SP s = work /\ read S0 s = word_add restore (word 2032) /\
            read statusreg s = status /\ read (memory :> bytes(ea,el)) s = ev /\
            read (memory :> bytes32(word(pc + got_memset))) s = mf /\
            read (memory :> bytes32(word_add restore (word 2028))) s = ra /\
            read (memory :> bytes32(word_add restore (word 2024))) s = saved 0 /\
            read (memory :> bytes32(word_add restore (word 2020))) s = saved 1 /\
            read (memory :> bytes32(word_add restore (word 2016))) s = saved 2 /\
            read (memory :> bytes32(word_add restore (word 2012))) s = saved 3 /\
            read (memory :> bytes32(word_add restore (word 2008))) s = saved 4 /\
            read (memory :> bytes32(word_add restore (word 2004))) s = saved 5 /\
            read (memory :> bytes32(word_add restore (word 2000))) s = saved 6 /\
            read (memory :> bytes32(word_add restore (word 1996))) s = saved 7 /\
            read (memory :> bytes32(word_add restore (word 1992))) s = saved 8 /\
            read (memory :> bytes32(word_add restore (word 1988))) s = saved 9 /\
            read (memory :> bytes32(word_add restore (word 1984))) s = saved 10 /\
            read (memory :> bytes32(word_add restore (word 1980))) s = saved 11 /\ read events s = e)
       (\s. read PC s = ra /\ C_RETURN s = status /\ read SP s = word_add restore (word 2032) /\
            read RA s = ra /\ read S0 s = saved 0 /\ read S1 s = saved 1 /\
            read S2 s = saved 2 /\ read S3 s = saved 3 /\ read S4 s = saved 4 /\
            read S5 s = saved 5 /\ read S6 s = saved 6 /\ read S7 s = saved 7 /\
            read S8 s = saved 8 /\ read S9 s = saved 9 /\ read S10 s = saved 10 /\
            read S11 s = saved 11 /\
            read (memory :> bytes(word_add work (word 32),kbytes)) s = 0 /\
            read (memory :> bytes(word_add work (word second),kbytes)) s = 0 /\
            read (memory :> bytes(word_add work (word third),lbytes)) s = 0 /\
            read (memory :> bytes(word_add work (word matrixoff),matbytes)) s = 0 /\
            read (memory :> bytes(word_add work (word seedoff),256)) s = 0 /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta [word_add work (word 32),total;word_add restore (word 1980),52;
               ea,el;word(pc + got_memset),4] [word_add work (word 32),total])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
        MAYCHANGE [memory :> bytes(word_add work (word 32),total)])`;;

let MLDSA_SIGN44_CLEAR_STMT = mldsa_signing_clear_stmt 0xaa58 `S10` 4 4;;

let MLDSA_SIGN44_ZERO_CALL_TAC exec first jump offset size =
  RV32_IMAGE_STEPS_TAC exec (first--(jump-1)) THEN
  RV32_JALR_STEP_TAC exec `word(pc + plt_memset):int32` jump THEN
  MLDSA_SIGNING_CALL_TAC exec "fill"
    [`read events s`;`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`;`read RA s`] (jump+1) THEN
  SUBGOAL_THEN (vsubst[mk_small_numeral offset,`ofs:num`;mk_small_numeral size,`n:num`;
                      mk_var("s" ^ string_of_int(jump+1),`:riscvstate`),`s:riscvstate`]
                  `read (memory :> bytes(word_add work (word ofs),n)) s = 0`)
    ASSUME_TAC THENL [MATCH_MP_TAC MLDSA_SIGNING_ZERO_BYTES THEN ASM_REWRITE_TAC[];ALL_TAC];;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CLEAR_AND_RETURN = assume_spec MLDSA_SIGN44_CLEAR_STMT;;
