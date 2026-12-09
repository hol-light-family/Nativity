(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_44_spec.ml";;

let MLDSA_SIGNING_LIST_BYTES = prove
 (MLDSA_SIGNING_LIST_BYTES_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `LENGTH(xs:byte list) = n` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:int32`;`LENGTH(xs:byte list)`;
    `num_of_bytelist(list_of_seq (\j. EL j (xs:byte list)) (LENGTH xs))`;`j:num`;`s:riscvstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LIST_OF_SEQ_EQ_SELF];ALL_TAC] THEN
  ASM_SIMP_TAC[MLD_NUM_OF_BYTELIST_LIST_OF_SEQ_DIGIT;WORD_VAL]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_MATRIX_CALL  =
  mldsa_signing_entry_to_matrix MLDSA_SIGN44_ENTER_EXEC
    (layout "mldsa44_signature_internal") 0xa490
    (layout "mldsa44_polyvec_matrix_expand_eager") 0xa1b8 ~lanes:(4,4) ~depth:576
    ~saved_mu:`S3` ~s4val:`\work (coins:int32). word_add work (word 0x70e0):int32`
    ~s8val:`\work (k:num). word_add work (word 0xac3c):int32`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_UNPACK_CALL MLDSA_NATIVE_UNPACK_SK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL;;
