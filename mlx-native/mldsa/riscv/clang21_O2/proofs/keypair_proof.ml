(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_spec.ml";;

let MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_COMPOSE  =
  mldsa_keypair_wrapper 44 4 4 1312 2560 (layout "mldsa44_keypair")
    (layout "mldsa44_keypair_internal");;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_COMPOSE  =
  mldsa_keypair_wrapper 65 6 5 1952 4032 (layout "mldsa65_keypair")
    (layout "mldsa65_keypair_internal");;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_COMPOSE  =
  mldsa_keypair_wrapper 87 8 7 2592 4896 (layout "mldsa87_keypair")
    (layout "mldsa87_keypair_internal");;
