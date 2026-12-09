(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/image.ml";;
needs "lib/layout.ml";;

let RV32_MLK_ZETAS_LOADED = prove
 (`!z s. bytes_loaded s (word z) mlk_zetas_data
         ==> !k. k < 128
                 ==> read(memory :> bytes16(word_add (word z) (word(2 * k))))
                     s = iword(EL k mlk_zetas)`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [LENGTH_MLK_ZETAS_DATA; MLK_ZETAS_DATA] o MATCH_MP RISCV_BYTES_LOADED_NUM) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word z:int32`; `MAP iword mlk_zetas:int16 list`; `128`;
                 `k:num`; `s:riscvstate`]
         READ_MEMORY_BYTES16_NUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_MLK_ZETAS; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EL_MAP THEN
  ASM_REWRITE_TAC[LENGTH_MLK_ZETAS]);;

let RV32_MLK_ZETAS_IMAGE_RULE load0 image =
  let img=fst(strip_comb(lhs(concl(SPEC_ALL image)))) in
  let offset = mk_small_numeral(layout "rodata_mlk_zetas") in
  let slice = ISPECL [`s:riscvstate`; `word pc:int32`; lhs(concl load0);
                      offset; `256`] BYTES_LOADED_SUB_LIST in
  let literal = (RAND_CONV(REWR_CONV load0) THENC SUB_LIST_CONV)
                (rand(rand(concl slice))) in
  let extracted = REWRITE_RULE[TRANS literal (SYM mlk_zetas_data); GSYM WORD_ADD] slice in
  prove
   (vsubst[img,mk_var("image",type_of img)] `!s pc addr_memcpy addr_memset addr_randombytes.
        ALL (\(a,bs). bytes_loaded s a bs)
            ((image:num->num->num->num->(int32#byte list)list)
             pc addr_memcpy addr_memset addr_randombytes)
        ==> !k. k < 128
                ==> read(memory :> bytes16(word_add (word(pc+rodata_mlk_zetas)) (word(2*k)))) s =
                    iword(EL k mlk_zetas)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[image; ALL; ADD_CLAUSES] THEN
    STRIP_TAC THEN MATCH_MP_TAC RV32_MLK_ZETAS_LOADED THEN MATCH_MP_TAC extracted THEN ASM_REWRITE_TAC[]);;
