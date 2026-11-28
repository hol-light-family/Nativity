(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kernel tomsg as the build asm uses it: the definitions, tactics and   *)
(* theorems of its standalone proof                                          *)
(* mlkem/x86/asm/kernels/proofs/mlkem_tomsg.ml, loaded with every proof      *)
(* assumed (see lib/relative.ml), so that the callers use them as contracts. *)
(* tomsg_proof.ml loads that file again and proves them.                     *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "x86/proofs/base.ml";;
needs "common/mlkem_mldsa.ml";;
needs "mlkem/x86/asm/lib/mlkem_bytes.ml";;
needs "mlkem/x86/asm/lib/mlkem_lanes.ml";;
needs "mlkem/x86/asm/lib/mlkem_codec_specs.ml";;
needs "x86/proofs/consttime.ml";;
needs "mlkem/x86/asm/kernels/proofs/signatures.ml";;

(relative_assuming ()) := true;;
loadt "mlkem/x86/asm/kernels/proofs/mlkem_tomsg.ml";;
(relative_assuming ()) := false;;
