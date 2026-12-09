(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_caddq_vec.ml";;

let MLDSA_NATIVE_POLYVECK_CADDQ_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_vec_caddq 4 (layout "mldsa44_polyveck_caddq") [20;32;48;72] [`S0`]);;
