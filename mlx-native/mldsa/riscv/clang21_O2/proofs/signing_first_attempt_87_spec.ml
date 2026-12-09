(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_first_attempt_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT  = assuming_proofs (fun () ->
  mldsa_signing_larger_entry_to_first_attempt MLDSA_SIGN87_ENTER_EXEC
    (layout "mldsa87_signature_internal") 0x199b0 0x132e4 0x13308 ~lanes:(7,8) ~depth:560
    `\(sp:int32) (s:riscvstate).
       read S11 s = word 0 /\ read S10 s = word_add sp (word 0x13ca0) /\ read S2 s = word 0x40000 /\
       read S3 s = word 7 /\ read S4 s = word 524168 /\ read S5 s = word 261768 /\ read S8 s = word_add sp (word 0x14120)`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ENTRY_TO_MATRIX_CALL
    MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MATRIX_RETURN_TO_LOOP);;
