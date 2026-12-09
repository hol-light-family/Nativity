(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_norm_gate.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_Z_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_z_norm_65" 0xec38 0xec4c 0xec54 0xee30 524092
    `\(sp:int32) a s. word_add sp (word 0xbd20) = a /\ read S4 s = word 524092`
    `\s. read S7 s = word 0xffffffff` `\sp:int32. []:(int32#num)list` [`S7`]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_R0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_r0_norm_65" 0xed18 0xed24 0xed28 0xee24 261692
    `\(sp:int32) a s. read S9 s = a /\ read S5 s = word 261692`
    `\s:riscvstate. T` `\sp:int32. []:(int32#num)list` []);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CT0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_ct0_norm_65" 0xed90 0xeda4 0xeda8 0xee24 261888
    `\(sp:int32) a s. word_add sp (word 0xe020) = a /\ read S2 s = word 0x40000`
    `\s:riscvstate. T` `\sp:int32. []:(int32#num)list` []);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_Z_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_z_norm_87" 0x1355c 0x13570 0x13578 0x13754 524168
    `\(sp:int32) a s. word_add sp (word 0x13d20) = a /\ read S4 s = word 524168`
    `\s. read S6 s = word 0xffffffff` `\sp:int32. []:(int32#num)list` [`S6`]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_R0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_r0_norm_87" 0x1363c 0x13648 0x1364c 0x13748 261768
    `\(sp:int32) a s. read S8 s = a /\ read S5 s = word 261768`
    `\s:riscvstate. T` `\sp:int32. []:(int32#num)list` []);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CT0_NORM_GATE  = assuming_proofs (fun () ->
  mldsa_signing_norm_gate "sign_ct0_norm_87" 0x136b4 0x136c8 0x136cc 0x13748 261888
    `\(sp:int32) a s. word_add sp (word 0x16920) = a /\ read S2 s = word 0x40000`
    `\s:riscvstate. T` `\sp:int32. []:(int32#num)list` []);;
