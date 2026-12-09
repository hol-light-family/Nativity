(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_c_spec.ml";;

let MLDSA_NATIVE_PACK_SIG_C_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_pack_sig_c 44 (layout "mldsa44_pack_sig_c") 32;;

let MLDSA_NATIVE_PACK_SIG_C_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_pack_sig_c 65 (layout "mldsa65_pack_sig_c") 48;;

let MLDSA_NATIVE_PACK_SIG_C_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  =
  mldsa_signing_pack_sig_c 87 (layout "mldsa87_pack_sig_c") 64;;
