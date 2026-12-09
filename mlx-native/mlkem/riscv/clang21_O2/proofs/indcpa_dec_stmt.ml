(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/lib/indcpa_dec_spec.ml";;

let indcpa_dec_full_stmt = indcpa_dec_image_stmt `rv32im_mlkem_multilevel_O2_image`;;

