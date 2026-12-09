(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/lib/enc_random_spec.ml";;

let rv32_enc_derand_contract_definition =
  rv32_enc_derand_image_definition `rv32im_mlkem_multilevel_O2_image`;;

let rv32_enc_derand_full_contract_unguarded =
  rv32_enc_derand_contract_definition false "rv32_enc_derand_full_contract_unguarded";;
let rv32_enc_derand_full_contract =
  rv32_enc_derand_contract_definition true "rv32_enc_derand_full_contract";;

let mlkem_random_enc_stmt guarded =
  let contract = if guarded then rv32_enc_derand_full_contract
                 else rv32_enc_derand_full_contract_unguarded in
  let symbol = fst(strip_comb(lhs(concl(SPEC_ALL contract)))) in
  rv32_random_enc_image_stmt `rv32im_mlkem_multilevel_O2_image` symbol false guarded;;

let MLKEM_RANDOM_ENC_STMT = mlkem_random_enc_stmt true;;
let MLKEM_RANDOM_ENC_UNGUARDED_STMT = mlkem_random_enc_stmt false;;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_ENC_STMT 512 2 800 768;;
let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_ENC_STMT 768 3 1184 1088;;
let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT = MLKEM_RANDOM_ENC_STMT 1024 4 1568 1568;;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
