(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_polyz_pack_spec.ml";;

let MLDSA_NATIVE_POLYZ_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_sign_packz 44 (layout "mldsa44_polyz_pack") 4 9 64 184 131072 mld_polyz_pack_17;;
