(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_wipe_return_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_WIPE_RETURN  =
  mldsa_verify_internal_wipe_return
    MLDSA_VERIFY_INTERNAL_65_WIPE MLDSA_VERIFY_INTERNAL_65_RETURN
    0xf948 0xfa90 0xfacc 0x9bc0;;

let MLDSA_VERIFY_INTERNAL_87_WIPE_RETURN  =
  mldsa_verify_internal_wipe_return
    MLDSA_VERIFY_INTERNAL_87_WIPE MLDSA_VERIFY_INTERNAL_87_RETURN
    0x14254 0x14398 0x143d4 0x10cc0;;
