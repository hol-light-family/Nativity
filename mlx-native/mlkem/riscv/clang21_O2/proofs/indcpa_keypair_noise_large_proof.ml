(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_large_spec.ml";;

let RV32_KEYPAIR_SKIP_EMPTY_LANE = prove
 (RV32_KEYPAIR_SKIP_EMPTY_LANE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE] THEN
  SUBGOAL_THEN `ASSIGNS(memory :> bytes(d:int32,0)) = (=):riscvstate->riscvstate->bool` SUBST1_TAC THENL
   [REWRITE_TAC[ASSIGNS_THM;FUN_EQ_THM;WRITE_COMPONENT_COMPOSE;bytes;
      REWRITE_RULE[strongly_valid_component] (STRONGLY_VALID_COMPONENT_CONV
         `strongly_valid_component (memory:(riscvstate,int32->byte)component)`)];
    REWRITE_TAC[SEQ_ID]]);;

let RV32_INDCPA_NOISE_K3_FULL = RV32_INDCPA_NOISE_LARGE_RULE 3 MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let RV32_INDCPA_NOISE_K4_FULL = RV32_INDCPA_NOISE_LARGE_RULE 4 MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
