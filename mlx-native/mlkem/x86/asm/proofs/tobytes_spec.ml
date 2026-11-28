(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kernel tobytes as the build asm uses it: the definitions, tactics     *)
(* and theorems of its standalone proof x86/proofs/mlkem_tobytes.ml,         *)
(* loaded with every proof assumed (see lib/relative.ml), so that the        *)
(* callers use them as contracts. tobytes_proof.ml loads that file again     *)
(* and proves them.                                                          *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;

(relative_assuming ()) := true;;
loadt "x86/proofs/mlkem_tobytes.ml";;
(relative_assuming ()) := false;;
