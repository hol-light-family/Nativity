(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_enter_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_65_full_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_sk_87_full_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_mu_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_seed_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_ENTRY_TO_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_entry_to_matrix MLDSA_SIGN65_ENTER_EXEC
    (layout "mldsa65_signature_internal") 0x100b0
    (layout "mldsa65_polyvec_matrix_expand_eager") 0xe9a4 ~lanes:(5,6) ~depth:576
    ~saved_mu:`S3` ~s4val:`\(work:int32) (coins:int32). coins`
    ~s8val:`\(work:int32) (k:num). word k:int32`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_UNPACK_CALL MLDSA_NATIVE_UNPACK_SK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MU MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_ENTRY_TO_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_entry_to_matrix MLDSA_SIGN87_ENTER_EXEC
    (layout "mldsa87_signature_internal") 0x199b0
    (layout "mldsa87_polyvec_matrix_expand_eager") 0x132e4 ~lanes:(7,8) ~depth:560
    ~saved_mu:`S10` ~s4val:`\(work:int32) (coins:int32). coins`
    ~s8val:`\(work:int32) (k:num). word k:int32`
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_UNPACK_CALL MLDSA_NATIVE_UNPACK_SK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MU MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL);;
