(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_stmt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/basemul_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_mulcache_compute_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_decompress_du_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_decompress_du_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_decompress_du_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_frombytes_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_d4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_d5_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_invntt_tomont_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_sub_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_reduce_image_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_tomsg_spec.ml";;
needs "mlkem/lib/mlkem_native_indcpa_dec.ml";;
needs "mlkem/riscv/clang21_O2/indcpa_dec_k2.ml";;
needs "mlkem/riscv/clang21_O2/indcpa_dec_k3.ml";;
needs "mlkem/riscv/clang21_O2/indcpa_dec_k4.ml";;

needs "mlkem/riscv/lib/indcpa_dec.ml";;

let indcpa_dec_callees k =
  let select a b c = el (k-2) [a;b;c] in
  ["du_trace",select MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "dv_trace",(if k=4 then MLKEM_NATIVE_POLY_DECOMPRESS_D5_CLANG21_O2_IMAGE_SUBROUTINE_FULL else MLKEM_NATIVE_POLY_DECOMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);
   "decode",select MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_FROMBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_FROMBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "ntt",select MLKEM_NATIVE_POLYVEC_NTT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_NTT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_NTT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "cache",select MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "basemul",select MLKEM_NATIVE_BASEMUL_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_BASEMUL_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL MLKEM_NATIVE_BASEMUL_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "invntt",MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "subtract",MLKEM_NATIVE_POLY_SUB_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "reduce",MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
   "tomsg",MLKEM_NATIVE_POLY_TOMSG_CLANG21_O2_IMAGE_SUBROUTINE_FULL];;

include Rv32_indcpa_dec(struct
  let segment = rv32im_mlkem_multilevel_O2_load1
  let code = [rv32im_mlkem_multilevel_O2_mlkem512_indcpa_dec_mc;
              rv32im_mlkem_multilevel_O2_mlkem768_indcpa_dec_mc;
              rv32im_mlkem_multilevel_O2_mlkem1024_indcpa_dec_mc]
  let loaded = MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
  let reads = MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
  let got_memset = MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET
  let memset_safe = MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_SAFE
  let memset_correct = MLKEM_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_CORRECT
  let callees = indcpa_dec_callees
  let frames k = (if k=4 then 32 else 16),0,16*(k-1)
end);;
