(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_seed_spec.ml";;

let MLDSA44_KEYPAIR_INTERNAL_SHAKE256_CALL  =
  MLDSA_RV32_KEYPAIR_SEED_RULE 44 4 4 0x97c8 0x9978 0x1060
    [`S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`] [`S9`,0x10a0; `S10`,0x1060];;

let MLDSA65_KEYPAIR_INTERNAL_SHAKE256_CALL  =
  MLDSA_RV32_KEYPAIR_SEED_RULE 65 6 5 0xe0fc 0xe294 0x1460
    [`S3`;`S4`;`S5`;`S6`;`S7`;`S8`] [];;

let MLDSA87_KEYPAIR_INTERNAL_SHAKE256_CALL  =
  MLDSA_RV32_KEYPAIR_SEED_RULE 87 8 7 0x129b8 0x12b50 0x1c60
    [`S2`;`S3`;`S4`;`S5`;`S6`;`S7`] [];;
