(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_wrapper_spec.ml";;

let MLDSA_KEYPAIR_SEED = prove
 (MLDSA_KEYPAIR_SEED_STMT,
  REPEAT GEN_TAC THEN EXISTS_TAC `read (memory :> bytes(buf,32)) (s:riscvstate)` THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC (ISPECL [`buf:int32`; `32`; `read memory (s:riscvstate)`] READ_BYTES_BOUND_ALT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;
