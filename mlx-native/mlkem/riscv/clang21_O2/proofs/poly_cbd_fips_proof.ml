(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_cbd_fips_spec.ml";;

let RV32_CBD_FIPS_FULL_RULE = RV32_CBD_FIPS_IMAGE_RULE
  `rv32im_mlkem_multilevel_O2_image` MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;;
