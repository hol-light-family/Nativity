(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT,
  mldsa_verify_prehash_wide_tac MLDSA_VERIFY_PREHASH87_EXEC
    MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_DISPATCH
    MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
    MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_RETURN
    0x121c0 0x14614
    `mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
     mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64))`);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC false MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT,
  MLDSA_VERIFY_PROJECT_TAC true MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLD_RV32_VERIFY87_PREHASH_MU = prove
 (`!h key cl pl.
      ~(mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl) = 0)
      ==> mldsa_verify87_mu (word 0) key []
            (mld_domain_separation_prefix h cl pl) 0 =
          mld_verify_mu 2592 key 0 0
            (mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl))
            (num_of_bytelist(mld_domain_separation_prefix h cl pl))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLDSA_VERIFY87_MU_VERIFY_MU;
               LENGTH_MLD_DOMAIN_SEPARATION_PREFIX] THEN
  REWRITE_TAC[LENGTH; num_of_bytelist]);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT
   ["h",`val(hashalg:int32)`;
    "cl",mld_rv32_vars `bytelist_of_num ctxlen u_C`;
    "pl",mld_rv32_vars `bytelist_of_num phlen u_PH`;
    "key",`pkb:num->byte`;
    "sg",`sigb:num->byte`]
   (Some `\D. \sig ph phlen ctx ctxlen pk (hashalg:int32) sigb pkb PH C
     (mf:int32) (mc:int32) pc base ra. D pc (word_add base (word 74544)) ra sig
     ph ctx pk (val hashalg) pkb sigb (bytelist_of_num ctxlen C)
     (bytelist_of_num phlen PH) mr`)
   []
   []
   (MLD_RV32_POST_TAC (MLD_RV32_CASES_TAC `val(hashalg:int32) = 0 \/
     mld_domain_separation_prefix_length (val hashalg) ctxlen phlen = 0`)
     [mldsa_verify87_ok; MLD_RV32_VERIFY87_PREHASH_MU; LENGTH_BYTELIST_OF_NUM]));;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLD_RV32_CORRECT_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = prove
 (MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT,
  MLD_RV32_SAFE_TAC
   MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
