(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ======================================================================= *)
(* Proofs of the contracts of mlkem_frommsg (see frommsg_spec.ml). The     *)
(* standalone proof of mlkem/arm/asm/kernels/proofs/mlkem_frommsg.ml runs  *)
(* here, in the job of this file, so that it runs once: it proves the      *)
(* correctness theorem and the safety theorem of the library, and the      *)
(* safety with the frame of the correctness theorem is made from them.     *)
(* ======================================================================= *)

needs "mlkem/arm/asm/proofs/frommsg_spec.ml";;
needs "mlkem/arm/asm/lib/mlkem_native2_framed.ml";;

loadt "mlkem/arm/asm/kernels/proofs/mlkem_frommsg.ml";;

let MLKEM_FROMMSG_NOIBT_SUBROUTINE_SAFE_FRAMED =
  framed_kernel_safe "mlkem_frommsg"
    MLKEM_FROMMSG_NOIBT_SUBROUTINE_CORRECT
    MLKEM_FROMMSG_EXEC;;

let MLKEM_FROMMSG_SUBROUTINE_SAFE_FRAMED = prove
 (MLKEM_FROMMSG_SUBROUTINE_SAFE_FRAMED_STMT,
  MATCH_ACCEPT_TAC
   (ARM_ADD_IBT_RULE mlkem_frommsg_mc mlkem_frommsg_tmc
      MLKEM_FROMMSG_NOIBT_SUBROUTINE_SAFE_FRAMED));;
