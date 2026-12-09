(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_65_spec.ml";;

let MLDSA_SIGN65_EXTMU_CORE  =
  mldsa_extmu_core_specialization rv32_mldsa65_core_full rv32_mldsa65_sign_extmu_core;;
