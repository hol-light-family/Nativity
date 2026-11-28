(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The decomposition of mldsa/model/mldsa_native_rounding.ml in the form     *)
(* that the gcc 12 -O2 code computes it, for SCALAR_LANE_TAC: the products   *)
(* by constants as the code does them, a multiplication or shifts and adds.  *)
(* ========================================================================= *)

(* The part that depends on AArch64; the rest is in                          *)
(* mldsa/lib/mldsa_native_rounding.ml.                                       *)

needs "mldsa/arm/lib/mldsa_native_scalar.ml";;
needs "mldsa/model/mldsa_native_rounding.ml";;
needs "mldsa/lib/mldsa_native_rounding.ml";;
