(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_seed.ml";;

(* Four 64-byte slots hold rho || byte(j) || byte(i) for i,j < 2.
   Each output row has two 512-byte polynomials. This block ends at the
   first instruction of the four-way rejection sampler. *)

let RV32_INDCPA_MATRIX_SEEDS_K2_PROOF () =
  let input i =
    let off = 2592+64*i in
    vsubst[mk_small_numeral off,`off:num`;mk_small_numeral(off+32),`tag:num`;
           mk_small_numeral((i mod 2) + 256*(i/2)),`ij:num`]
     `read(memory :> bytes256 (word_add sp (word off))) s = rho /\
      read(memory :> bytes16 (word_add sp (word tag))) s = word ij` in
  let data = mk_abs(`s:riscvstate`,list_mk_conj(map input (0--3))) in
  let stmt = `?f. !e (sp:int32) (rho:int256) pc.
    aligned 4 (word pc:int32) /\ aligned 4 sp /\
    nonoverlapping (word_add sp (word 2592),226) (word pc,libmlkem_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+0x8890) /\ read SP s = sp /\
            read S4 s = word_add sp (word 5664) /\ read S8 s = word_add sp (word 2620) /\
            read (memory :> bytes256 (word_add sp (word 5728))) s = rho /\ read events s = e)
       (\s. read PC s = word(pc+mlkem_poly_rej_uniform_x4) /\ read RA s = word(pc+0x89bc) /\
            read S4 s = word_add sp (word 4640) /\ read S7 s = word 1 /\
            read S8 s = word_add sp (word 3616) /\ read S9 s = word_add sp (word 2592) /\
            C_ARGUMENTS [word_add sp (word 3616);word_add sp (word 4128);
                         word_add sp (word 4640);word_add sp (word 5152);word_add sp (word 2592)] s /\
            SEEDS sp rho s /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
                  memaccess_inbounds es [word_add sp (word 5728),32] [word_add sp (word 2592),226]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4; S7; S8; S9; S10; S11] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 2592),226)])` in
  let stmt = vsubst[list_mk_abs([`sp:int32`;`rho:int256`],data),`SEEDS:int32->int256->riscvstate->bool`] stmt in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem512_indcpa_keypair_derand" in
  RV32_INDCPA_MATRIX_SEEDS_RULE exec 5728 75 stmt;;

let RV32_INDCPA_MATRIX_SEEDS_K2 = assuming_proofs RV32_INDCPA_MATRIX_SEEDS_K2_PROOF;;
