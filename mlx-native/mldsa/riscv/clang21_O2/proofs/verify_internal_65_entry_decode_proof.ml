(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_entry_decode_spec.ml";;

let MLDSA_VERIFY_INTERNAL_65_ENTRY_AND_DECODE_Z = prove
 (MLDSA_VERIFY_INTERNAL_65_ENTRY_AND_DECODE_Z_STMT,
  MLDSA_VERIFY_ENTRY_DECODE_TAC MLDSA_VERIFY_INTERNAL_65_ENTRY_AFTER_MEMCPY
    MLDSA_VERIFY_INTERNAL_65_DECODE_Z mldsa_verify65_local_sp
    (layout "mldsa65_verify_internal",0xf568,0x9d00,0x8420,0x9860));;
