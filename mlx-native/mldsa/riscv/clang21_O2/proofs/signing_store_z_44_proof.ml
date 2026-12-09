(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_store_z_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z0  =
  mldsa_sign44_store_z 0 0xa490;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z1  =
  mldsa_sign44_store_z 1 0xa574;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z2  =
  mldsa_sign44_store_z 2 0xa650;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_STORE_Z3  =
  mldsa_sign44_store_z 3 0xa72c;;
