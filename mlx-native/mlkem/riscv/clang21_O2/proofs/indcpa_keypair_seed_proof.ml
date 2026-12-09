(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_seed_spec.ml";;

let MLKEM512_INDCPA_KEYPAIR_SHA3_512_CALL = RV32_INDCPA_SEED_RULE 2 0x86cc 0x888c 0x1620
  [`S3`,0x1680; `S4`,0x1620; `S5`,0x1660; `S6`,0x1620; `S8`,0xa3c];;

let MLKEM768_INDCPA_KEYPAIR_SHA3_512_CALL = RV32_INDCPA_SEED_RULE 3 0xbb60 0xbd18 0x2720
  [`S3`,0x2780; `S4`,0x2760; `S5`,0x2720];;

let MLKEM1024_INDCPA_KEYPAIR_SHA3_512_CALL = RV32_INDCPA_SEED_RULE 4 0x2fec 0x318c 0x3c20
  [`S3`,0x3c20; `S6`,0x143c];;
