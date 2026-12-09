(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* The lemmas and tactics of mlkem/riscv/lib/keccak_absorb_once.ml for the
   code of mlk_keccak_absorb_once in this image. The proof of the function
   and the proofs of its inlined copies (in the rejection sampling and the
   noise sampling) use them. *)

needs "mlkem/riscv/clang21_O2/keccak_absorb_once.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccak_absorb_once_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_xor_bytes_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_permute_spec.ml";;
needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memset_plt_spec.ml";;
needs "mlkem/riscv/lib/keccak_absorb_once.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/full.ml";;

include Rv32_keccak_absorb_once(struct
  let image_def = rv32im_mlkem_multilevel_O2_image
  let segment_def = rv32im_mlkem_multilevel_O2_load1
  let mc = rv32im_mlkem_multilevel_O2_mlk_keccak_absorb_once_mc
  let reads = MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
  let loaded = MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED
  let got_memset = MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET
  let xor_full = MLKEM_NATIVE_KECCAKF1600_XOR_BYTES_CLANG21_O2_IMAGE_SUBROUTINE_FULL
  let permute_full = MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL
end);;
