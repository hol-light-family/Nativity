(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_random_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203_terminates.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_safety_contracts.ml";;
needs "mlkem/riscv/lib/random_wrapper_imports.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_random_rule.ml";;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR = assuming_proofs (fun () ->
  MLKEM_RANDOM_ENC_RULE ~safe:true 512
    (RV32_SAFE_IMPORT_STMT RV32_RANDOM_SAFE_OBSERVATION MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR = assuming_proofs (fun () ->
  MLKEM_RANDOM_ENC_RULE ~safe:true 768
    (RV32_SAFE_IMPORT_STMT RV32_RANDOM_SAFE_OBSERVATION MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR = assuming_proofs (fun () ->
  MLKEM_RANDOM_ENC_RULE ~safe:true 1024
    (RV32_SAFE_IMPORT_STMT RV32_RANDOM_SAFE_OBSERVATION MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;
