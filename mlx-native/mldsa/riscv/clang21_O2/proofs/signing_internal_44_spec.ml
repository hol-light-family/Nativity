(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

(* Deterministic signing contract specialized at depth 49248 in the public proof. *)
let rv32_mldsa44_core_full =
  mldsa_signing_core 44 (layout "mldsa44_signature_internal") "rv32_mldsa44_core_full";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_specialize.ml";;

let MLDSA_SIGN44_EXTMU_CORE  = assuming_proofs (fun () ->
  mldsa_extmu_core_specialization rv32_mldsa44_core_full rv32_mldsa44_sign_extmu_core);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL =
  mldsa_extmu_full_from_core
    MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR MLDSA_SIGN44_EXTMU_CORE;;
