(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/enc_random_link_rule.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_random_safety_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;

(* The reference API exposes only the public key and RNG failure flag to
   its trace. K3's matrix generation needs copied seed bytes at three
   return addresses to establish that observation on this image. *)
let RV32_ENC_SAFE_API_RULE sites depth full wrapper =
  let args,body = strip_forall full in
  let lib = subst [`memcpy_safety_contract`,`memcpy_full_contract`] (lhand body) in
  let callee = subst [`rv32_enc_derand_safe_contract`,`rv32_enc_derand_full_contract`] (rand body) in
  let imports = match sites with None -> lib | Some copies -> mk_conj(lib,copies) in
  let det = list_mk_forall(args,mk_imp(imports,callee)) in
  let api = RV32_ENC_LINK_RULE depth (ASSUME det) wrapper in
  concl api,DISCH det api;;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_FROM_DERAND =
  RV32_ENC_SAFE_API_RULE None 13552
    MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
    MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_FROM_DERAND =
  RV32_ENC_SAFE_API_RULE None 19632
    MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
    MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR;;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_FROM_DERAND =
  RV32_ENC_SAFE_API_RULE None 26096
    MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
    MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_STMT,
    MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_FROM_DERAND =
  RV32_ENC_SAFE_API_RULE (Some rv32_matrix_seed_copies) 19632
    MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT
    MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_MODULAR;;
