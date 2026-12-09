(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_store_z_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_STORE_Z_AND_ADVANCE  =
  mldsa_signing_store_z "sign_store_z_65" 0xec58 (layout "mldsa65_pack_sig_z") 0xeb98 5 48
    0xbd20 `S8` `S9` `S10` `S11`
    MLDSA_NATIVE_PACK_SIG_Z_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_STORE_Z_AND_ADVANCE  =
  mldsa_signing_store_z "sign_store_z_87" 0x1357c (layout "mldsa87_pack_sig_z") 0x134bc 7 64
    0x13d20 `S7` `S8` `S9` `S3`
    MLDSA_NATIVE_PACK_SIG_Z_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;
