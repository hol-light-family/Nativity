(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_t0_shared_spec.ml";;

let mldsa_polyt0_unpack_shared_slice  =
  mldsa_unpack8_slice mldsa_polyt0_unpack_shared_mc 0x194 13 6 4096
    mld_polyt0_unpack mldsa_unpack_t0_events;;
