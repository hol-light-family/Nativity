(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_ntt.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

let RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST_STMT =
 `!a:int32 (l:int32 list) n j s:riscvstate.
        read (memory :> bytes(a,4 * n)) s = num_of_wordlist l /\
        LENGTH l = n /\ j < n
        ==> read (memory :> bytes32(word_add a (word(4 * j)))) s = EL j l`;;

let RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST = assume_spec RV32_READ_MEMORY_BYTES32_NUM_OF_WORDLIST_STMT;;

let RV32_MLD_ZETAS_LOADED_STMT =
 `!z s. bytes_loaded s (word z) mld_zetas_data
         ==> !k. k < 256
                 ==> read(memory :> bytes32(word_add (word z) (word(4 * k))))
                     s = mld_zeta k`;;

let RV32_MLD_ZETAS_LOADED = assume_spec RV32_MLD_ZETAS_LOADED_STMT;;

let RV32_MLD_ZETAS_IMAGE  = assuming_proofs (fun () ->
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
    STRIP_TAC THEN MATCH_MP_TAC RV32_MLD_ZETAS_LOADED THEN MATCH_MP_TAC extracted THEN ASM_REWRITE_TAC[]));;
