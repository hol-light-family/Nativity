(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_enter_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_UNPACK_CALL  =
  mldsa_signing_unpack_call MLDSA_SIGN65_ENTER_EXEC (layout "mldsa65_signature_internal")
    (layout "mldsa65_unpack_sk") 0x100b0 0xbc20 6 `S3`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_UNPACK_CALL  =
  mldsa_signing_unpack_call MLDSA_SIGN87_ENTER_EXEC (layout "mldsa87_signature_internal")
    (layout "mldsa87_unpack_sk") 0x199b0 0x13c20 8 `S2`;;
