(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "mldsa/riscv/clang21_O2/proofs/poly_use_hint_32_full_spec.ml";;

needs "lib/riscv/image_lift.ml";;

let MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?trace. !e a h x y pc ra addr_memcpy addr_memset addr_randombytes.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
    aligned 4 a /\ aligned 4 h /\ aligned 4 ra /\
    ALL (nonoverlapping (a,1024)) [h,1024;word pc,libmldsa_size]
    ==> ensures riscv
      (\s. ALL (\(p,b). bytes_loaded s p b)
             (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
           read PC s = word(pc + mldsa65_poly_use_hint) /\ read RA s = ra /\
           C_ARGUMENTS [a;h] s /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\
           (!i. i<256 ==> read(memory :> bytes32(word_add h (word(4*i)))) s = y i) /\
           read events s = e)
      (\s. read PC s = ra /\
           (!i. i<256 ==> read(memory :> bytes32(word_add a (word(4*i)))) s =
                          mld_poly_use_hint_32 x y i) /\
           read events s = APPEND (trace a h pc ra x y) e /\
           memaccess_inbounds (trace a h pc ra x y) [a,1024;h,1024] [a,1024])
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0;T1;T2] ,,
       MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(a,1024)])`;;

let MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_USE_HINT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
