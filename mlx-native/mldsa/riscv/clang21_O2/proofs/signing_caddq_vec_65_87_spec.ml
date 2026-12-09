(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_caddq_vec.ml";;

let MLDSA_NATIVE_POLYVECK_CADDQ_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_vec_caddq 6 (layout "mldsa65_polyveck_caddq") [24;36;52;64;80;116] [`S0`;`S1`]);;

let MLDSA_NATIVE_POLYVECK_CADDQ_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_vec_caddq 8 (layout "mldsa87_polyveck_caddq") [24;36;52;64;80;100;120;156]
    [`S0`;`S1`]);;
