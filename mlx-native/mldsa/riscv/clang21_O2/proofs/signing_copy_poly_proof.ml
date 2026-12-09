(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_copy_poly_spec.ml";;

let MLDSA_SIGNING_EQUAL_POLYS,MLDSA_SIGNING_COPY_POLY_FULL  =
  mldsa_signing_copy_words 256;;

let MLDSA_SIGNING_EQUAL_POLYVECS_44,MLDSA_SIGNING_COPY_POLYVEC_44_FULL  =
  mldsa_signing_copy_words 1024;;
