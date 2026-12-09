(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_rng_failure_spec.ml";;

let MLDSA44_KEYPAIR_RNG_FAILURE_RETURN  =
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 44 (layout "mldsa44_keypair");;

let MLDSA65_KEYPAIR_RNG_FAILURE_RETURN  =
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 65 (layout "mldsa65_keypair");;

let MLDSA87_KEYPAIR_RNG_FAILURE_RETURN  =
  MLDSA_RV32_KEYPAIR_RNG_FAILURE_RULE 87 (layout "mldsa87_keypair");;

let MLDSA44_KEYPAIR_RNG_DISPATCH  =
  mldsa_keypair_public_dispatch 44 (layout "mldsa44_keypair") (layout "mldsa44_keypair_internal");;

let MLDSA65_KEYPAIR_RNG_DISPATCH  =
  mldsa_keypair_public_dispatch 65 (layout "mldsa65_keypair") (layout "mldsa65_keypair_internal");;

let MLDSA87_KEYPAIR_RNG_DISPATCH  =
  mldsa_keypair_public_dispatch 87 (layout "mldsa87_keypair") (layout "mldsa87_keypair_internal");;
