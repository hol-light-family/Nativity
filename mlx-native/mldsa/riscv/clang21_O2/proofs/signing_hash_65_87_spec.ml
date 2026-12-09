(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_hash_44_spec.ml";;

let MLDSA_SIGNING_H65_ABSORB2  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0xf100 8 `S4` `S5`);;

let MLDSA_SIGNING_H65_ABSORB3  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0xf118 8 `S2` `S3`);;

let MLDSA_NATIVE_H65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_hash_image 65 (layout "mld_H65") MLDSA_SIGNING_H65_ABSORB2
    MLDSA_SIGNING_H65_ABSORB3);;

(* The compiler specializes H87 to a 64-byte output. Its entry takes
   seven arguments, and the SHAKE context begins at the local SP. *)
let MLDSA_SIGNING_H87_ABSORB2  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0x13a10 0 `S3` `S4`);;

let MLDSA_SIGNING_H87_ABSORB3  = assuming_proofs (fun () ->
  mldsa_signing_hash_absorb 0x13a28 0 `S1` `S2`);;

let MLDSA_NATIVE_H87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_signing_hash_image 87 (layout "mld_H87") MLDSA_SIGNING_H87_ABSORB2
    MLDSA_SIGNING_H87_ABSORB3);;
