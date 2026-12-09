(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_gate.ml";;

let mldsa_sign44_norm_gate name entry call branch target bound setup after extra =
  mldsa_signing_norm_gate name entry call branch target bound setup after extra
    (if target=0xa918 then [`S10`] else []);;

let mldsa_sign44_z_gate name start =
  mldsa_sign44_norm_gate name start (start+20) (start+28) 0xa918 130994
    `\(sp:int32) a s. word_add sp (word 0x7120) = a /\ read S6 s = word 130994`
    `\s. read S10 s = word 0xffffffff` `\sp:int32. []:(int32#num)list`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_z_gate "signature_44_z0_norm" 0xa470);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z1_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_z_gate "signature_44_z1_norm" 0xa554);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z2_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_z_gate "signature_44_z2_norm" 0xa630);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_Z3_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_z_gate "signature_44_z3_norm" 0xa70c);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_R0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_norm_gate "signature_44_r0_norm" 0xa7dc 0xa7e8 0xa7ec 0xa8f0 95154
    `\sp a s. read S11 s = a /\ read(memory :> bytes32(word_add sp (word 28))) s = word 95154`
    `\s:riscvstate. T` `\sp:int32. [word_add sp (word 28),4]`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CT0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_sign44_norm_gate "signature_44_ct0_norm" 0xa854 0xa86c 0xa870 0xa8f0 95232
    `\(sp:int32) a (s:riscvstate). word_add sp (word 0x8c20) = a`
    `\s:riscvstate. T` `\sp:int32. []:(int32#num)list`);;
