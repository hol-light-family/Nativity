(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The kernel sha3_keccak_f1600_alt2 as the build asm uses it: the           *)
(* definitions, tactics and theorems of its standalone proof                 *)
(* mlkem/x86/asm/kernels/proofs/sha3_keccak_f1600_alt2.ml, loaded with every *)
(* proof assumed (see lib/relative.ml), so that the callers use them as      *)
(* contracts. sha3_keccak_f1600_alt2_proof.ml loads that file again and      *)
(* proves them.                                                              *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/keccak_spec.ml";;
needs "mlkem/x86/asm/lib/keccak_avx2.ml";;
needs "x86/proofs/consttime.ml";;
needs "mlkem/x86/asm/kernels/proofs/signatures.ml";;

(relative_assuming ()) := true;;
loadt "mlkem/x86/asm/kernels/proofs/sha3_keccak_f1600_alt2.ml";;
(relative_assuming ()) := false;;
