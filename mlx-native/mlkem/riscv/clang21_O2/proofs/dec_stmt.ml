(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/lib/dec_api_spec.ml";;

let dec_api_terms = rv32_dec_api_terms [992;1344;1824] [11648;16832;22400];;
let dec_full_stmt = rv32_dec_full_stmt dec_api_terms `rv32im_mlkem_multilevel_O2_image`;;
