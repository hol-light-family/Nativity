(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_87_projections_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_extmu_87_spec.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT,
  MLDSA_VERIFY_FIPS204_MU_TAC
    MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT
    `mu<2 EXP 512` `muaddr:int32` MLDSA_VERIFY65_MU_FIPS204);;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT,
  MLDSA_VERIFY_FIPS204_MU_TAC
    MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT
    `mu<2 EXP 512` `muaddr:int32` MLDSA_VERIFY87_MU_FIPS204);;

(* ------------------------------------------------------------------------- *)
(* The theorems in the form of the AArch64 builds, from those above          *)
(* (mldsa/riscv/lib/api_restate.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT
   ["muaddr",`mu:int32`;
    "mu",`num_of_bytelist (mul:byte list)`;
    "key",`\i. EL i (pkl:byte list)`;
    "sg",`\i. EL i (sigl:byte list)`]
   None
   []
   []
   (MLD_RV32_POST_TAC MLD_RV32_RET_TAC [MLD_RV32_LIST_OF_SEQ_EL;
     MLD_RV32_BYTELIST_OF_LIST; MLD_RV32_BYTELIST_PREFIX_64;
     MLD_RV32_VERIFY_STATUS_ZX]));;

let MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204 = prove
 (MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_STMT,
  MLD_RV32_RESTATE_TAC
   MLDSA_NATIVE_VERIFY_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT
   ["muaddr",`mu:int32`;
    "mu",`num_of_bytelist (mul:byte list)`;
    "key",`\i. EL i (pkl:byte list)`;
    "sg",`\i. EL i (sigl:byte list)`]
   None
   []
   []
   (MLD_RV32_POST_TAC MLD_RV32_RET_TAC [MLD_RV32_LIST_OF_SEQ_EL;
     MLD_RV32_BYTELIST_OF_LIST; MLD_RV32_BYTELIST_PREFIX_64;
     MLD_RV32_VERIFY_STATUS_ZX]));;
