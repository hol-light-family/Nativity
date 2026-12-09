(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image.ml";;
needs "mldsa/riscv/clang21_O2/libmldsa.ml";;
needs "mldsa/riscv/clang21_O2/poly_shiftl.ml";;
needs "mldsa/riscv/clang21_O2/poly_chknorm.ml";;

(* PT_LOAD 1 contains both symbols. The three relocated import addresses
   are arbitrary here since neither symbol reads a GOT slot. *)
let MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED = prove
 (`!s load_bias addr_memcpy addr_memset addr_randombytes.
     4 divides load_bias /\
     ALL (\(a,bs). bytes_loaded s a bs)
         (rv32im_mldsa_multilevel_O2_image
            load_bias addr_memcpy addr_memset addr_randombytes)
     ==> aligned_bytes_loaded s (word (load_bias + 0x4440))
           rv32im_mldsa_multilevel_O2_load1`,
  REWRITE_TAC[rv32im_mldsa_multilevel_O2_image; ALL; aligned_bytes_loaded_word] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIVIDES_ADD THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV);;

let mldsa_clang21_O2_image_code offset size mc =
  let segment = RISCV_SEGMENT_CODE_RULE rv32im_mldsa_multilevel_O2_load1
                  0x4440 mc (offset,offset + size) in
  let image = MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED in
  GENL (fst(strip_forall(concl image))) (IMP_TRANS (SPEC_ALL image) (SPEC_ALL segment));;

let MLDSA_NATIVE_POLY_SHIFTL_CLANG21_O2_IMAGE_CODE =
  mldsa_clang21_O2_image_code
    rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_offset
    rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_size
    rv32im_mldsa_multilevel_O2_mldsa_poly_shiftl_mc;;

let MLDSA_NATIVE_POLY_CHKNORM_CLANG21_O2_IMAGE_CODE =
  mldsa_clang21_O2_image_code
    rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_offset
    rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_size
    rv32im_mldsa_multilevel_O2_mldsa_poly_chknorm_mc;;
