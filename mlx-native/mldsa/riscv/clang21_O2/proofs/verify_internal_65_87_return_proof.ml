(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_return_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_RETURN  =
  mldsa_verify_internal_return
    (MLDSA_SIGNING_EXEC "verify_internal_65_return" (0xfa90,0xfacc)) 0xfa90;;

let MLDSA_VERIFY_INTERNAL_87_RETURN  =
  mldsa_verify_internal_return
    (MLDSA_SIGNING_EXEC "verify_internal_87_return" (0x14398,0x143d4)) 0x14398;;
