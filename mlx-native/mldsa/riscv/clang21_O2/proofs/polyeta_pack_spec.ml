(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "lib/riscv/image_exec.ml";;

needs "lib/riscv/image_lift.ml";;

needs "lib/riscv/steps.ml";;

needs "riscv/proofs/consttime.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_packing.ml";;

let MLDSA_PACK_READ_LOW8_STMT =
 `!p:int32 x s:riscvstate. read(memory :> bytes32 p) s = x
      ==> read(memory :> bytes8 p) s = word_zx x`;;

let MLDSA_PACK_READ_LOW8 = assume_spec MLDSA_PACK_READ_LOW8_STMT;;

let MLDSA_PACK_WEAKEN = MESON[ENSURES_PREPOSTCONDITION_THM]
 `ensures step P Q C ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) ==> ensures step P' Q' C`;;
