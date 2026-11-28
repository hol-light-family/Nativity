(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* Proofs of the contracts of the function mlkem1024_pke_decrypt in the    *)
(* image (see pke_decrypt_k4_spec.ml).                                     *)
(* ======================================================================= *)

needs "mlkem/arm/asm/proofs/pke_decrypt_k4_spec.ml";;
needs "mlkem/arm/asm/lib/mlkem_native2_api.ml";;
needs "mlkem/arm/asm/lib/mlkem_native2_kem.ml";;
needs "mlkem/arm/asm/lib/mlkem_native2_kem_safe.ml";;

let MLKEM1024_PKE_DECRYPT_EXEC =
  MLKEM_NATIVE2_IMAGE_EXEC ["mlkem1024_pke_decrypt"];;

let MLKEM_NATIVE_PKE_DECRYPT_K4_ASM_IMAGE_SUBROUTINE_CORRECT = prove
 (MLKEM_NATIVE_PKE_DECRYPT_K4_ASM_IMAGE_SUBROUTINE_CORRECT_STMT,
  MLKEM_NATIVE2_PKE_DECRYPT_CORRECT_TAC 4 MLKEM1024_PKE_DECRYPT_EXEC);;

let MLKEM_NATIVE_PKE_DECRYPT_K4_ASM_IMAGE_SUBROUTINE_SAFE = time prove
 (MLKEM_NATIVE_PKE_DECRYPT_K4_ASM_IMAGE_SUBROUTINE_SAFE_STMT,
  MLKEM_NATIVE2_PKE_DECRYPT_SAFE_TAC 4 MLKEM1024_PKE_DECRYPT_EXEC);;
