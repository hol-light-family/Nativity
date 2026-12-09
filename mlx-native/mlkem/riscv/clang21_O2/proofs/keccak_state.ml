(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "lib/riscv/image_lift.ml";;

needs "lib/riscv/keccak_xor.ml";;

let KECCAK_EXEC_PRE_TAC = W(fun (_,w) ->
  let s,pre = dest_abs (rand(rator(rator w))) in
  let code = vsubst [s,`s:riscvstate`]
    `aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` in
  ENSURES_PRECONDITION_TAC (mk_abs(s,mk_conj(code,snd(dest_conj pre)))) THEN
  CONJ_TAC THENL [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  ASM_MESON_TAC[MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED; RISCV_PAGE_ALIGNED_PC];
                  ALL_TAC]);;


needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "lib/riscv/calls.ml";;

let KECCAK_IMAGE_CALL_TAC ?rewrites =
  RV32_RESTORED_IMAGE_CALL_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS ?rewrites;;
