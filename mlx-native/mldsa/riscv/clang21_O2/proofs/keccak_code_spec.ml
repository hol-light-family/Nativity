(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/steps.ml";;

needs "common/keccak_spec.ml";;

needs "mldsa/riscv/clang21_O2/keccakf1600_permute.ml";;

needs "mldsa/riscv/clang21_O2/keccakf1600_extract_bytes.ml";;

needs "mldsa/riscv/clang21_O2/keccakf1600_xor_bytes.ml";;

(* The code of the Keccak functions in the image. The scalar permutation
   is split around the AUIPC and ADDI at offsets 0x188 and 0x18c, which
   form the address of the round constants: that address depends on where
   the binary puts the constants, and MLDSA_KECCAKF1600_ROUND_TABLE_ADDRESS
   below gives it. The rest of the code is the same as in the ML-KEM
   binary. *)
let MLDSA_KECCAKF1600_EXTRACT_CODE =
  mldsa_clang21_O2_image_code (layout "mldsa_keccakf1600_extract_bytes") 0x24
    rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_extract_bytes_mc;;

let MLDSA_KECCAKF1600_XOR_CODE =
  mldsa_clang21_O2_image_code (layout "mldsa_keccakf1600_xor_bytes") 0x30
    rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_xor_bytes_mc;;

let mldsa_keccak_permute_code first size =
  let mc = rv32im_mldsa_multilevel_O2_mldsa_keccakf1600_permute_mc in
  let slice = list_mk_comb(`SUB_LIST:(num#num)->byte list->byte list`,
                [mk_pair(mk_small_numeral first,mk_small_numeral size);lhs(concl mc)]) in
  let body = (RAND_CONV(REWR_CONV mc) THENC SUB_LIST_CONV) slice in
  mldsa_clang21_O2_image_code (layout "mldsa_keccakf1600_permute"+first) size body;;

let MLDSA_KECCAKF1600_PROLOGUE_CODE = mldsa_keccak_permute_code 0 0x188;;

let MLDSA_KECCAKF1600_REMAINDER_CODE = mldsa_keccak_permute_code 0x190 (0x1850-0x190);;

let MLDSA_KECCAKF1600_ROUND_PAIR_CODE = mldsa_keccak_permute_code 0x19c 0x1520;;

let MLDSA_KECCAKF1600_ROUND_TABLE_ADDRESS  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mldsa_keccakf1600_round_table_address" (0x517c,0x5184) in
  prove
   (`!pc. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+0x517c))
      (\s. read PC s = word(pc+0x5184) /\ read A0 s = word(pc + rodata_mld_KeccakF_RoundConstants))
      (MAYCHANGE [PC;A0])`,
    GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN RV32_IMAGE_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD;GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV)));;

let MLDSA_NATIVE_KECCAKF1600_CLANG21_O2_ROUND_CONSTANTS  = assuming_proofs (fun () ->
  let offset = layout "rodata_mld_KeccakF_RoundConstants" in
  let slice = ISPECL [`s:riscvstate`; `word pc:int32`; `rv32im_mldsa_multilevel_O2_load0`;
                      mk_small_numeral offset; `192`] BYTES_LOADED_SUB_LIST in
  let slice_th = (RAND_CONV(REWR_CONV rv32im_mldsa_multilevel_O2_load0) THENC SUB_LIST_CONV)
                   (rand(rand(concl slice))) in
  let bytes = rhs(concl slice_th) in
  let len = LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,bytes)) in
  let number = prove
   (mk_eq(mk_comb(`num_of_bytelist`,bytes),`num_of_wordlist round_constants`),
    REWRITE_TAC[round_constants; num_of_bytelist; num_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!s pc addr_memcpy addr_memset addr_randombytes.
       ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
       ==> read (memory :> bytes(word(pc + rodata_mld_KeccakF_RoundConstants),192)) s =
           num_of_wordlist round_constants`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32im_mldsa_multilevel_O2_image; ALL; ADD_CLAUSES] THEN
    STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP RISCV_BYTES_LOADED_NUM o MATCH_MP slice) THEN
    REWRITE_TAC[slice_th; len; number; GSYM WORD_ADD]));;
