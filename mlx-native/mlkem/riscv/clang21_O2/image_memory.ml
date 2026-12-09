(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image_memory.ml";;
needs "mlkem/riscv/clang21_O2/libmlkem.ml";;

let mlkem_clang21_O2_got_length =
  RISCV_SEGMENT_LENGTH_RULE rv32im_mlkem_multilevel_O2_load3;;

(* Each R_RISCV_JUMP_SLOT holds the low 32 bits of its resolved address.
   Derive its offset from the preceding bytes of the relocated segment
   and match it against the generated layout. *)

let MLKEM_NATIVE_CLANG21_O2_GOT_WORD_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rv32im_mlkem_multilevel_O2_image; ALL; ITLIST; bytes_loaded_append;
              LENGTH_SUB_LIST; mlkem_clang21_O2_got_length; LENGTH_BYTELIST_OF_NUM;
              GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN MATCH_MP_TAC RISCV_LOADED_WORD32 THEN ASM_REWRITE_TAC[];;

let MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY = prove
 (`!s pc addr_memcpy addr_memset addr_randombytes.
     ALL (\(addr,bs). bytes_loaded s addr bs)
         (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
     ==> read (memory :> bytes32 (word (pc + got_memcpy))) s = word addr_memcpy`,
  MLKEM_NATIVE_CLANG21_O2_GOT_WORD_TAC);;

let MLKEM_NATIVE_CLANG21_O2_GOT_MEMSET = prove
 (`!s pc addr_memcpy addr_memset addr_randombytes.
     ALL (\(addr,bs). bytes_loaded s addr bs)
         (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
     ==> read (memory :> bytes32 (word (pc + got_memset))) s = word addr_memset`,
  MLKEM_NATIVE_CLANG21_O2_GOT_WORD_TAC);;

let MLKEM_NATIVE_CLANG21_O2_GOT_RANDOMBYTES = prove
 (`!s pc addr_memcpy addr_memset addr_randombytes.
     ALL (\(addr,bs). bytes_loaded s addr bs)
         (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)
     ==> read (memory :> bytes32 (word (pc + got_randombytes))) s = word addr_randombytes`,
  MLKEM_NATIVE_CLANG21_O2_GOT_WORD_TAC);;

let MLKEM_NATIVE_CLANG21_O2_IMAGE_READS =
  RISCV_IMAGE_READS_RULE rv32im_mlkem_multilevel_O2_image
    (map RISCV_SEGMENT_LENGTH_RULE
       [rv32im_mlkem_multilevel_O2_load0; rv32im_mlkem_multilevel_O2_load1;
        rv32im_mlkem_multilevel_O2_load2] @ [mlkem_clang21_O2_got_length]);;
