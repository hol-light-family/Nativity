(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_ntt_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_CHALLENGE_NTT  =
  mldsa_verify_internal_65_87_ntt "verify_internal_65_challenge_ntt"
    0xf6f8 0x8020 4;;

let MLDSA_VERIFY_INTERNAL_65_T1_NTT  =
  mldsa_verify_internal_65_87_ntt "verify_internal_65_t1_ntt"
    0xf764 0x20 2;;

let MLDSA_VERIFY_INTERNAL_87_CHALLENGE_NTT  =
  mldsa_verify_internal_65_87_ntt "verify_internal_87_challenge_ntt"
    0x14004 0xe820 4;;

let MLDSA_VERIFY_INTERNAL_87_T1_NTT  =
  mldsa_verify_internal_65_87_ntt "verify_internal_87_t1_ntt"
    0x14070 0x20 2;;
