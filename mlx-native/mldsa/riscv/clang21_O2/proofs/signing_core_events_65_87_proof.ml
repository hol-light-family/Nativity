(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_events_65_87_spec.ml";;

let MLDSA_SIGN65_REACHED_CHALLENGE  =
  mldsa_sign_wide_reached_challenge (layout "mldsa65_poly_challenge") 0xeb68 0xc120 0x10820
    49 48 0x10850
  13106 18 mld_sign_declass_65 MLDSA_SIGN65_REACHED_TAG;;

let MLDSA_SIGN87_REACHED_CHALLENGE  =
  mldsa_sign_wide_reached_challenge (layout "mldsa87_poly_challenge") 0x1348c 0x14120
    0x1a120 60 64 0x1a160
  9361 24 mld_sign_declass_87 MLDSA_SIGN87_REACHED_TAG;;
