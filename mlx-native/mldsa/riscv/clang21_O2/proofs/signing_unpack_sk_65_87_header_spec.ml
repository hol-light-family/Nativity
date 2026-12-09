(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_44_spec.ml";;

let MLDSA_NATIVE_UNPACK_SK_65_CLANG21_O2_SEEDS_AND_ETA_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_header "unpack_sk_65_seeds" (layout "mldsa65_unpack_sk")
    (layout "mldsa65_polyvecl_unpack_eta") 4032);;

let MLDSA_NATIVE_UNPACK_SK_87_CLANG21_O2_SEEDS_AND_ETA_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_header "unpack_sk_87_seeds" (layout "mldsa87_unpack_sk")
    (layout "mldsa87_polyvecl_unpack_eta") 4896);;
