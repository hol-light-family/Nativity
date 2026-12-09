(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_exit_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_EXIT_AND_RETURN  =
  mldsa_signing_exit MLDSA_SIGN44_EXIT_STMT MLDSA_SIGN44_EXIT_EXEC 0xaa58 2420
    [0xaa6c,32,4096;0xaa94,4128,4096;0xaabc,8224,4096;0xaae4,12320,16384;0xab0c,28704,256] 0xab50;;
