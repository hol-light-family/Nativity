(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/pk_from_sk_norm.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_eta_87_spec.ml";;

let MLDSA_NATIVE_POLYVECK_UNPACK_ETA_CHKNORM_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pk_from_sk_s2_norm (layout "mldsa87_polyveck_unpack_eta_chknorm") 0x120e0 96
    `mld_polyeta_unpack_2` (layout "mldsa87_polyeta_unpack")
    MLDSA_NATIVE_POLYETA_UNPACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL [0x11fa4;0x11fc8;0x11fec;0x12010;0x12038;0x1205c;0x12080;0x120a8]);;
