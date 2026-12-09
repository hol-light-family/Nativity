(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_challenge_image_65_87_spec.ml";;

let MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK = prove
 (MLDSA_SIGN_CHALLENGE_SIGNS_FROM_BLOCK_STMT,
  let sample len =
    REWRITE_RULE[ARITH_RULE `8*8=64`;ARITH_RULE `8*136=1088`]
      (MP (SPECL [`seedlen:num`;`challenge:num`;mk_small_numeral len] MLDSA_SHAKE256_FIRST_OUTPUT)
          (ARITH_RULE (vsubst [mk_small_numeral len,`len:num`] `len<=136`))) in
  let clip = REWRITE_RULE[ARITH_RULE `8*8=64 /\ MIN 136 8=8`]
    (SPECL [`a:int32`;`136`;`8`;`read memory (s:riscvstate)`]
      (INST_TYPE [`:32`,`:N`] READ_BYTES_MOD)) in
  REPEAT GEN_TAC THEN REWRITE_TAC[sample 136;
    GSYM (READ_MEMORY_MERGE_CONV 1 `read(memory :> bytes64(a:int32)) (s:riscvstate)`)] THEN DISCH_THEN
   (MP_TAC o AP_TERM `\n:num. n MOD 2 EXP 64`) THEN BETA_TAC THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN;ARITH_RULE `MIN 1088 64=64`;mld_poly_challenge_signs;sample 8] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [GSYM VAL_EQ] THEN
  REWRITE_TAC[BYTES64_WBYTES;READ_COMPONENT_COMPOSE;VAL_READ_WBYTES;DIMINDEX_64;
              ARITH_RULE `64 DIV 8=8`;VAL_WORD;MOD_MOD_REFL;clip]);;

let MLDSA_NATIVE_POLY_CHALLENGE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_sign_challenge_image "mldsa65_poly_challenge" (layout "mldsa65_poly_challenge") 49 48;;

let MLDSA_NATIVE_POLY_CHALLENGE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_sign_challenge_image "mldsa87_poly_challenge" (layout "mldsa87_poly_challenge") 60 64;;
