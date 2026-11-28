(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kernel basemul_k3 as the build asm_avx512 uses it: the definitions,   *)
(* tactics and theorems of its standalone proof                              *)
(* mlkem/x86/asm/kernels/proofs/mlkem_basemul_k3.ml, loaded with every proof *)
(* assumed (see lib/relative.ml), so that the callers use them as contracts. *)
(* basemul_k3_proof.ml loads that file again and proves them.                *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;

(relative_assuming ()) := true;;
loadt "mlkem/x86/asm/kernels/proofs/mlkem_basemul_k3.ml";;
(relative_assuming ()) := false;;
