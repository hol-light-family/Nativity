(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_public_44_spec.ml";;

let MLDSA_SIGN44_NATIVE_EXTMU_CORE  =
  mldsa_extmu_core_specialization rv32_mldsa44_native_core_full rv32_mldsa44_native_extmu_core;;

