(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kernel add_reduce as the build asm_avx512 uses it: the definitions,   *)
(* tactics and theorems of its standalone proof                              *)
(* mlkem/x86/asm/kernels/proofs/mlkem_add_reduce.ml, loaded with every proof *)
(* assumed (see lib/relative.ml), so that the callers use them as contracts. *)
(* add_reduce_proof.ml loads that file again and proves them.                *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;
needs "x86/proofs/consttime.ml";;
needs "mlkem/x86/asm/kernels/proofs/signatures.ml";;

(relative_assuming ()) := true;;
loadt "mlkem/x86/asm/kernels/proofs/mlkem_add_reduce.ml";;
(relative_assuming ()) := false;;
