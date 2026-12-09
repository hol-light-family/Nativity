(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

let MLDSA_SIGNING_HASH64 = prove
 (MLDSA_SIGNING_HASH64_STMT,
  GEN_TAC THEN MP_TAC(SPECL [`LENGTH(xs:byte list)`;`num_of_bytelist xs`;`64`] MLDSA_SHAKE256_FIRST_OUTPUT) THEN
  REWRITE_TAC[MLDSA_SIGNING_SHAKE256_BYTES;ARITH_RULE `64<=136`;ARITH_RULE `8*64=512`] THEN MESON_TAC[]);;

let MLDSA_NATIVE_H44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_hash_image 44 (layout "mld_H44") MLDSA_SIGNING_H44_ABSORB2
    MLDSA_SIGNING_H44_ABSORB3;;
