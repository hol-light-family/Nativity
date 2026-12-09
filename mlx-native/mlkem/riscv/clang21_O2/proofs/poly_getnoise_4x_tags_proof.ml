(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_tags_spec.ml";;

let RV32_NOISE_NONCE = prove
 (RV32_NOISE_NONCE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `33=32+1`;
    READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE; READ_BYTES_BYTES8; FIPS203_NUM_OF_BYTELIST_APPEND] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[num_of_bytelist; ADD_CLAUSES; MULT_CLAUSES]);;

let MLKEM512_NOISE4_TAGS = RV32_NOISE_TAGS_RULE "mlkem512_poly_getnoise_eta1_4x" false 192;;

let MLKEM768_NOISE4_TAGS = RV32_NOISE_TAGS_RULE "mlkem768_poly_getnoise_eta1_4x" false 128;;

let MLKEM1024_NOISE4_TAGS = RV32_NOISE_TAGS_RULE "mlkem1024_poly_getnoise_eta1_4x" false 128;;

let MLKEM512_NOISE1122_TAGS = RV32_NOISE_TAGS_RULE "mlkem512_poly_getnoise_eta1122_4x" true 192;;
