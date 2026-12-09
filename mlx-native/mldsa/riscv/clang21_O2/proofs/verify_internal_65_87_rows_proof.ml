(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_rows_spec.ml";;

let MLDSA_VERIFY_PACKED_ROW_32 = prove
 (MLDSA_VERIFY_PACKED_ROW_32_STMT,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(128*r+j) DIV 128 = r /\ (128*r+j) MOD 128 = j` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `j:num`;
                    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `r:num`] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[mld_polyvec_pack;mld_polyw1_pack_32;MLD_POLY_OF_POLYVEC;
      ARITH_RULE `j<128 ==> 2*j<256 /\ 2*j+1<256`]]);;

let MLDSA_VERIFY_INTERNAL_65_ROWS  =
  mldsa_verify_internal_large_rows 6 5 55 3248 0xf720 0xf800 0xf948
    `rv32im_mldsa_multilevel_O2_verify_internal_row_65_mc:byte list` MLDSA_VERIFY_INTERNAL_65_ROW;;

let MLDSA_VERIFY_INTERNAL_87_ROWS  =
  mldsa_verify_internal_large_rows 8 7 75 4544 0x1402c 0x1410c 0x14254
    `rv32im_mldsa_multilevel_O2_verify_internal_row_87_mc:byte list` MLDSA_VERIFY_INTERNAL_87_ROW;;
