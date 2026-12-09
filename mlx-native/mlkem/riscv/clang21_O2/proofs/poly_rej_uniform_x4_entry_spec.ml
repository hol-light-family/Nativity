(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake_init_image_spec.ml";;

let RV32_REJ_X4_EXEC = MLKEM_RANDOM_WRAPPER_EXEC "mlkem_poly_rej_uniform_x4";;
let RV32_REJ_X4_INIT_EXEC = RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1
  (layout "load1") mlkem_native_shake128x4_init_clang21_O2_mc
  (layout_range "mlkem_shake128x4_init");;

(* Both INDCPA callers enter with a 32-byte-aligned SP. The sampler reserves
   2944 bytes before its first call. Its init leaf immediately returns, then
   the sampler passes four 34-byte inputs at a 64-byte stride to absorb. *)

let RV32_REJ_X4_ABSORB_ARGS_STMT =
 `?f. !e sp pc ra a0 a1 a2 a3 seed.
     aligned 4 (word pc:int32) /\ aligned 32 sp /\
     nonoverlapping (word_add sp (word 2892),52) (word pc,libmlkem_size)
     ==> ensures riscv
       (\s. aligned_bytes_loaded s (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1 /\
            read PC s = word(pc+mlkem_poly_rej_uniform_x4) /\
            read SP s = word_add sp (word 2944) /\ read RA s = ra /\
            C_ARGUMENTS [a0;a1;a2;a3;seed] s /\ read events s = e)
       (\s. read PC s = word(pc+mlkem_shake128x4_absorb_once) /\
            read RA s = word(pc+0xaf04) /\ read SP s = sp /\
            read S0 s = word_add sp (word 2944) /\
            read S1 s = a3 /\ read S2 s = a2 /\ read S3 s = a1 /\
            read S4 s = a0 /\ read S5 s = seed /\
            read(memory :> bytes32(word_add sp (word 2940))) s = ra /\
            C_ARGUMENTS [word_add sp (word 32);seed;word_add seed (word 64);
                         word_add seed (word 128);word_add seed (word 192);word 34] s /\
            (?es. read events s = APPEND es e /\ es = f sp pc /\
                  memaccess_inbounds es [] [word_add sp (word 2892),52]))
       (MAYCHANGE [PC;SP;RA;A0;A1;A2;A3;A4;A5;S0;S1;S2;S3;S4;S5] ,, MAYCHANGE [events] ,,
        MAYCHANGE [memory :> bytes(word_add sp (word 2892),52)])`;;

let RV32_REJ_X4_ABSORB_ARGS = assume_spec RV32_REJ_X4_ABSORB_ARGS_STMT;;
