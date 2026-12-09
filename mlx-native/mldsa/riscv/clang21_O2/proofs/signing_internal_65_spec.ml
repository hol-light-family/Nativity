(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;

(* Pending full deterministic signing core and transitive stack depth. *)
let rv32_mldsa65_core_full =
  mldsa_signing_core 65 (layout "mldsa65_signature_internal") "rv32_mldsa65_core_full";;

needs "mldsa/riscv/clang21_O2/proofs/signing_core_specialize.ml";;

let MLDSA_SIGN65_EXTMU_CORE  = assuming_proofs (fun () ->
  mldsa_extmu_core_specialization rv32_mldsa65_core_full rv32_mldsa65_sign_extmu_core);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL =
  mldsa_extmu_full_from_core
    MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR MLDSA_SIGN65_EXTMU_CORE;;
