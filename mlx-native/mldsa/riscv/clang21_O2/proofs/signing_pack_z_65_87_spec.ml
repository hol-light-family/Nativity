(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_z_spec.ml";;

let MLDSA_NATIVE_POLYZ_PACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_packz 65 (layout "mldsa65_polyz_pack") 2 5 128 120 524288 mld_polyz_pack_19);;

let MLDSA_NATIVE_POLYZ_PACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_packz 87 (layout "mldsa87_polyz_pack") 2 5 128 120 524288 mld_polyz_pack_19);;

let MLDSA_NATIVE_PACK_SIG_Z_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_pack_sig_z 65 (layout "mldsa65_pack_sig_z") (layout "mldsa65_polyz_pack") 48
    640 5 7 mld_polyz_pack_19
    MLDSA_NATIVE_POLYZ_PACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_NATIVE_PACK_SIG_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_pack_sig_z 87 (layout "mldsa87_pack_sig_z") (layout "mldsa87_polyz_pack") 64
    640 7 7 mld_polyz_pack_19
    MLDSA_NATIVE_POLYZ_PACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
