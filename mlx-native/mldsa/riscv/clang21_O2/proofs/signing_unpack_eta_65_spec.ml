(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly.ml";;

let MLDSA_NATIVE_POLYETA_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_unpack_clang21_O2_full mldsa_polyeta_unpack_4_slice
    rv32_mldsa_polyeta_unpack_4_mc (layout "mldsa65_polyeta_unpack"));;
