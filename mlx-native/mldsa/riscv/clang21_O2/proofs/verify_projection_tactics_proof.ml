(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_projection_tactics_spec.ml";;

let MLDSA_VERIFY_READ_MU_BOUND = prove
 (MLDSA_VERIFY_READ_MU_BOUND_STMT,
  REWRITE_TAC[READ_COMPONENT_COMPOSE;GSYM(ARITH_RULE `8 * 64=512`);READ_BYTES_BOUND]);;
