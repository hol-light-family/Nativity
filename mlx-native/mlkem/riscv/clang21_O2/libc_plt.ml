(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/image_memory.ml";;
needs "lib/riscv/image_exec.ml";;

(* Apply this rule to a specialized PLT call to take its instruction bytes
   and resolved function address from the four relocated PT_LOADs. *)

let MLKEM_NATIVE_CLANG21_O2_LIBC_IMAGE_CALL_RULE entry slot_offset got =
  let target = rhs(rand(concl(SPEC_ALL got))) in
  let args = [`pc:num`; `addr_memcpy:num`; `addr_memset:num`;
              `addr_randombytes:num`] in
  prove
 (list_mk_forall(args, vsubst [entry,`entry:num`; slot_offset,`slot:num`; target,`f:int32`]
   `!P Q C.
     aligned 4 (word pc:int32) /\
     ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1))
              rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc + entry) /\
            read (memory :> bytes32(word(pc + slot))) s = f /\ P s) Q C
     ==> ensures riscv
           (\s. ALL (\(a,bs). bytes_loaded s a bs)
                  (rv32im_mlkem_multilevel_O2_image
                     pc addr_memcpy addr_memset addr_randombytes) /\
                read PC s = word(pc + entry) /\ P s) Q C`),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_PRECONDITION_THM)) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED;
                got; ALIGNED_WORD]);;
