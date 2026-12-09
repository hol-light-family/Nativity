(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_pack_hint_65_87_spec.ml";;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_PATHS = map mldsa_sign87_pack_hint_path (0--8);;

let MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_sign_wide_pack_hint_full 8 75 4544 (layout "mldsa87_pack_sig_h")
    MLDSA_NATIVE_PACK_SIG_H_87_CLANG21_O2_PATHS);;
