(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/unpack_pk_t1_spec.ml";;

let MLDSA_NATIVE_UNPACK_PK_T1_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_unpack_pk_t1 "44" (layout "mldsa44_unpack_pk_t1") 4;;

let MLDSA_NATIVE_UNPACK_PK_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_unpack_pk_t1 "65" (layout "mldsa65_unpack_pk_t1") 6;;

let MLDSA_NATIVE_UNPACK_PK_T1_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_unpack_pk_t1 "87" (layout "mldsa87_unpack_pk_t1") 8;;
