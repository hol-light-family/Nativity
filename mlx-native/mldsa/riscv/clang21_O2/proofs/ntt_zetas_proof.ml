(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/ntt_zetas_spec.ml";;

let RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST = prove
 (RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(ISPECL [`l:int32 list`; `j:num`] NUM_OF_WORDLIST_EL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       can (term_match [] `read c s`) (lhs(concl th))
    then REWRITE_TAC[GSYM th] else failwith "") THEN
  REWRITE_TAC[BYTES32_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `32 * j = 8 * (4 * j)`;
              ARITH_RULE `4294967296 = 2 EXP (8 * 4)`;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC);;

let RV32_MLD_ZETAS_LOADED = prove
 (RV32_MLD_ZETAS_LOADED_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [LENGTH_MLD_ZETAS_DATA; MLD_ZETAS_DATA] o MATCH_MP RISCV_BYTES_LOADED_NUM) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_zeta] THEN
  MP_TAC(ISPECL [`word z:int32`; `MAP iword mld_zetas:int32 list`; `256`;
                 `k:num`; `s:riscvstate`]
         RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_MLD_ZETAS; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EL_MAP THEN
  ASM_REWRITE_TAC[LENGTH_MLD_ZETAS]);;

let RV32_MLD_ZETAS_IMAGE  =
  let offset = mk_small_numeral(layout "rodata_mld_zetas") in
  let slice = ISPECL [`s:riscvstate`; `word pc:int32`; `rv32im_mldsa_multilevel_O2_load0`;
                      offset; `1024`] BYTES_LOADED_SUB_LIST in
  let literal = (RAND_CONV(REWR_CONV rv32im_mldsa_multilevel_O2_load0) THENC SUB_LIST_CONV)
                (rand(rand(concl slice))) in
  let extracted = REWRITE_RULE[TRANS literal (SYM mld_zetas_data); GSYM WORD_ADD] slice in
  prove
   (`!s pc addr_memcpy addr_memset addr_randombytes.
        ALL (\(a,bs). bytes_loaded s a bs)
            (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
        ==> !k. k < 256
                ==> read(memory :> bytes32(word_add (word(pc + rodata_mld_zetas)) (word(4*k)))) s =
                    mld_zeta k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32im_mldsa_multilevel_O2_image; ALL; ADD_CLAUSES] THEN
    STRIP_TAC THEN MATCH_MP_TAC RV32_MLD_ZETAS_LOADED THEN MATCH_MP_TAC extracted THEN ASM_REWRITE_TAC[]);;
