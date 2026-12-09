(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_spec.ml";;

needs "mlkem/riscv/lib/cbd_fips.ml";;

let RV32_CBD_FIPS_FULL_RULE = assuming_proofs (fun () -> RV32_CBD_FIPS_IMAGE_RULE
  `rv32im_mlkem_multilevel_O2_image` MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED);;

let MLKEM_NATIVE_POLY_CBD2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  RV32_CBD_FIPS_FULL_RULE 2 MLKEM_POLY_CBD2_CLANG21_O2_FULL RV32_CBD2_FIPS_COEFF;;
let MLKEM_NATIVE_POLY_CBD3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  RV32_CBD_FIPS_FULL_RULE 3 MLKEM_POLY_CBD3_CLANG21_O2_FULL RV32_CBD3_FIPS_COEFF;;
