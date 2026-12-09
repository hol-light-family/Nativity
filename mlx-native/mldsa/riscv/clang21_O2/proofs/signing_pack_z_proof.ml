(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_z_spec.ml";;

let MLDSA_NATIVE_PACK_SIG_Z_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_sign_pack_sig_z 44 (layout "mldsa44_pack_sig_z") (layout "mldsa44_polyz_pack") 32
    576 4 6 mld_polyz_pack_17
    MLDSA_NATIVE_POLYZ_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
