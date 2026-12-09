(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_extmu_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU = prove
 (MLDSA_VERIFY_INTERNAL_65_EXTERNAL_MU_STMT,
  MLDSA_VERIFY_EXTERNAL_MU_TAC "verify_internal_65_extmu" 0xf5a4 0x98a0);;

let MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU = prove
 (MLDSA_VERIFY_INTERNAL_87_EXTERNAL_MU_STMT,
  MLDSA_VERIFY_EXTERNAL_MU_TAC "verify_internal_87_extmu" 0x13eb0 0x108a0);;
