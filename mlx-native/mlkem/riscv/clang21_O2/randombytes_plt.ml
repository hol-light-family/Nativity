(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libc_plt.ml";;

(* randombytes@plt in the executable PT_LOAD. The segment rule in
   RISCV_IMAGE_EXEC_RULE checks all 16 bytes against the imported image.
   The JALR writes t1, so the return address in ra survives the transfer. *)

let rv32im_mlkem_multilevel_O2_plt_randombytes_mc = define_assert_word_list
  "rv32im_mlkem_multilevel_O2_plt_randombytes_mc"
  (term_of_bytes (Bytes.of_string
     "\x17\x2e\x00\x00\x03\x2e\x8e\x08\x67\x03\x0e\x00\x13\x00\x00\x00"))
  [0x00002e17;   (* auipc t3,0x2 *)
   0x088e2e03;   (* lw    t3,136(t3) *)
   0x000e0367;   (* jalr  t1,0(t3) *)
   0x00000013];; (* nop *)

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_plt_randombytes_mc (layout_range "plt_randombytes");;

let MLKEM_NATIVE_RANDOMBYTES_PLT_CLANG21_O2_IMAGE_CALL =
  MLKEM_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE
    `plt_randombytes:num` `got_randombytes:num` MLKEM_NATIVE_CLANG21_O2_GOT_RANDOMBYTES;;
