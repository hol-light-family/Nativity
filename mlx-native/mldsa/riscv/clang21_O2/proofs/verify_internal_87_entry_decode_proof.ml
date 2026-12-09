(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_87_entry_decode_spec.ml";;

let MLDSA_VERIFY_INTERNAL_87_ENTRY_AND_DECODE_Z = prove
 (MLDSA_VERIFY_INTERNAL_87_ENTRY_AND_DECODE_Z_STMT,
  MLDSA_VERIFY_ENTRY_DECODE_TAC MLDSA_VERIFY_INTERNAL_87_ENTRY_AFTER_MEMCPY
    MLDSA_VERIFY_INTERNAL_87_DECODE_Z mldsa_verify87_local_sp
    (layout "mldsa87_verify_internal",0x13e74,0x10e00,0xec20,0x10860));;
