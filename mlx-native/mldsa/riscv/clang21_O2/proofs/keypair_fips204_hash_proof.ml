(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_fips204_hash_spec.ml";;

let MLDSA44_KEYPAIR_HASH_PACK_FIPS204  =
  mldsa_rv32_keypair_tr_fips 1312 MLDSA44_KEYPAIR_HASH_PACK;;

let MLDSA65_KEYPAIR_HASH_PACK_FIPS204  =
  mldsa_rv32_keypair_tr_fips 1952 MLDSA65_KEYPAIR_HASH_PACK;;

let MLDSA87_KEYPAIR_HASH_PACK_FIPS204  =
  mldsa_rv32_keypair_tr_fips 2592 MLDSA87_KEYPAIR_HASH_PACK;;
