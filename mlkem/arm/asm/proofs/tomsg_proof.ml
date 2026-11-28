(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* Proofs of the contracts of mlkem_tomsg (see tomsg_spec.ml). The         *)
(* standalone proof of mlkem/arm/asm/kernels/proofs/mlkem_tomsg.ml runs    *)
(* here, in the job of this file, so that it runs once: it proves the      *)
(* correctness theorem and the safety theorem of the library, and the      *)
(* safety with the frame of the correctness theorem is made from them.     *)
(* ======================================================================= *)

needs "mlkem/arm/asm/proofs/tomsg_spec.ml";;
needs "mlkem/arm/asm/lib/mlkem_native2_framed.ml";;

loadt "mlkem/arm/asm/kernels/proofs/mlkem_tomsg.ml";;

let MLKEM_TOMSG_NOIBT_SUBROUTINE_SAFE_FRAMED =
  framed_kernel_safe "mlkem_tomsg"
    MLKEM_TOMSG_NOIBT_SUBROUTINE_CORRECT
    MLKEM_TOMSG_EXEC;;

let MLKEM_TOMSG_SUBROUTINE_SAFE_FRAMED = prove
 (MLKEM_TOMSG_SUBROUTINE_SAFE_FRAMED_STMT,
  MATCH_ACCEPT_TAC
   (ARM_ADD_IBT_RULE mlkem_tomsg_mc mlkem_tomsg_tmc
      MLKEM_TOMSG_NOIBT_SUBROUTINE_SAFE_FRAMED));;
