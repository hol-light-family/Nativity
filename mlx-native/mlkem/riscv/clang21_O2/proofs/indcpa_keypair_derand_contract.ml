(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_256_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;

needs "mlkem/riscv/lib/indcpa_keypair_contract.ml";;

let rv32_indcpa_keypair_derand_full_contract =
  rv32_indcpa_keypair_image_definition "rv32_indcpa_keypair_derand_full_contract"
    `rv32im_mlkem_multilevel_O2_image`;;
