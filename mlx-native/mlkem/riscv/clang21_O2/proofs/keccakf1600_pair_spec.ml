(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/keccakf1600_pair_slice_spec.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/image_exec.ml";;

let MLKEM_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem_keccakf1600_permute_mc
    (layout_range "mlkem_keccakf1600_permute");;

let RV32_KECCAK_PAIR_STMT =
  rv32_keccak_pair_statement `rv32im_mlkem_multilevel_O2_load1` `word(pc+load1):int32`
    `word(pc+0x6d60):int32` `word(pc+0x8280):int32` `word pc:int32,libmlkem_size`;;

let RV32_KECCAK_PAIR = assume_spec RV32_KECCAK_PAIR_STMT;;
