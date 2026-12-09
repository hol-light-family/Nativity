(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_enter_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_UNPACK_CALL  =
  mldsa_signing_unpack_call MLDSA_SIGN44_ENTER_EXEC (layout "mldsa44_signature_internal")
    (layout "mldsa44_unpack_sk") 0xa490 0x7020 4 `S3`;;
