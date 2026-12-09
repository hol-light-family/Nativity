(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_seed_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_gamma1_shake_44_spec.ml";;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_SEEDS  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_seeds "sign_gamma1_seeds_65" 0xce64 true);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_65_CLANG21_O2_SHAKE  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_shake "sign_gamma1_shake_65" 0xcef4 true);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_SEEDS  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_seeds "sign_gamma1_seeds_87" 0x11210 true);;

let MLDSA_NATIVE_POLY_UNIFORM_GAMMA1_4X_87_CLANG21_O2_SHAKE  = assuming_proofs (fun () ->
  mldsa_signing_gamma1_shake "sign_gamma1_shake_87" 0x112a0 true);;
