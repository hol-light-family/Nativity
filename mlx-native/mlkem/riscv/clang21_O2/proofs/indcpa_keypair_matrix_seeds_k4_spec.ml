(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_seed.ml";;

let RV32_INDCPA_MATRIX_SEEDS_K4_PROOF () =
  let input i =
    let off = 5152+64*i in
    vsubst[mk_small_numeral off,`off:num`;mk_small_numeral(off+32),`tag:num`;
           mk_small_numeral i,`ij:num`]
     `read(memory :> bytes256 (word_add sp (word off))) s = rho /\
      read(memory :> bytes16 (word_add sp (word tag))) s = word ij` in
  let data = mk_abs(`s:riscvstate`,list_mk_conj(map input (0--3))) in
  let stmt = `?f. !e (sp:int32) (rho:int256) pc.
    aligned 4 (word pc:int32) /\ aligned 4 sp /\
    nonoverlapping (word_add sp (word 5152),226) (word pc,libmlkem_size)
    ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+0x3190) /\ read SP s = sp /\
            read S3 s = word_add sp (word 15392) /\ read S6 s = word_add sp (word 5180) /\
            read (memory :> bytes256 (word_add sp (word 15456))) s = rho /\ read events s = e)
       (\s. read PC s = word(pc+mlkem_poly_rej_uniform_x4) /\ read RA s = word(pc+0x32c8) /\
            read S3 s = word 1 /\ read S6 s = word_add sp (word 5180) /\
            read S8 s = word_add sp (word 5152) /\ read S10 s = word_add sp (word 7200) /\ read S11 s = word 3 /\
            C_ARGUMENTS [word_add sp (word 7200);word_add sp (word 7712);
                         word_add sp (word 8224);word_add sp (word 8736);word_add sp (word 5152)] s /\
            SEEDS sp rho s /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
                  memaccess_inbounds es [word_add sp (word 15456),32] [word_add sp (word 5152),226]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3; S4; S5; S7; S8; S10; S11] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 5152),226)])` in
  let stmt = vsubst[list_mk_abs([`sp:int32`;`rho:int256`],data),`SEEDS:int32->int256->riscvstate->bool`] stmt in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC "mlkem1024_indcpa_keypair_derand" in
  RV32_INDCPA_MATRIX_SEEDS_RULE exec 15456 78 stmt;;

let RV32_INDCPA_MATRIX_SEEDS_K4 = assuming_proofs RV32_INDCPA_MATRIX_SEEDS_K4_PROOF;;
