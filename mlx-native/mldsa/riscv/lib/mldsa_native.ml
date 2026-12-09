(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools for the proofs of mldsa-native's compiled RV32IM code that do not   *)
(* depend on the build, the counterpart of mldsa/arm/lib/mldsa_native.ml:    *)
(* the lemmas of mldsa/lib/mldsa_native.ml, those on bytes in memory of      *)
(* lib/riscv/mlkem_bytes.ml, the tactics for vectors of polynomials of       *)
(* lib/mlkem_native_image.ml, and the lemmas on lists of                     *)
(* common/mlkem_mldsa.ml (such as EL_SUB_LIST_GEN).                          *)
(*                                                                           *)
(* RV32IM has no flags: the registers that a function may change are those   *)
(* of MAYCHANGE_REGS_PERMITTED_BY_ABI, which the tactics of                  *)
(* mldsa/lib/mldsa_native.ml know by the AArch64 and x86 name.               *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;

let MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI =
  MAYCHANGE_REGS_PERMITTED_BY_ABI;;

needs "common/mlkem_mldsa.ml";;
needs "mldsa/lib/mldsa_native.ml";;
needs "lib/riscv/mlkem_bytes.ml";;
needs "lib/mlkem_native_image.ml";;
