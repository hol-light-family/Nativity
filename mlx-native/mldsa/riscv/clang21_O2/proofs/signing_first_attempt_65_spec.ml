(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_first_attempt_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_65_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT  = assuming_proofs (fun () ->
  mldsa_signing_larger_entry_to_first_attempt MLDSA_SIGN65_ENTER_EXEC
    (layout "mldsa65_signature_internal") 0x100b0 0xe9a4 0xe9e4 ~lanes:(5,6) ~depth:576
    `\(sp:int32) (s:riscvstate).
       read S3 s = word 0 /\ read S6 s = word_add sp (word 0xbca0) /\ read S2 s = word 0x40000 /\
       read S4 s = word 524092 /\ read S5 s = word 261692 /\ read S9 s = word_add sp (word 0xc120) /\ read S11 s = word 5 /\
       read(memory :> bytes32(word_add sp (word 28))) s = word 6144 /\ read(memory :> bytes32(word_add sp (word 24))) s = word 13105`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ENTRY_TO_MATRIX_CALL
    MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MATRIX_RETURN_TO_LOOP);;
