(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_random_common_spec.ml";;

let MLDSA_SIGNING_PURE_MU = prove
 (MLDSA_SIGNING_PURE_MU_STMT,
  SIMP_TAC[mldsa_sign; mldsa_sign_internal; rv32_mldsa_mu; GSYM NOT_LE]);;
