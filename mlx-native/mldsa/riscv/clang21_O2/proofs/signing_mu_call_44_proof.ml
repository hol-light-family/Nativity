(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mu_call_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MU_CALL  =
  mldsa_signing_mu_call "signature_mu_select" 0xa068 (layout "mld_H44") false;;
