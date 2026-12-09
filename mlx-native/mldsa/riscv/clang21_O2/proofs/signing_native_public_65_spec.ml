(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_65_87.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_public_65.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign65_native_model MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign65_native_model MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign65_native_model MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign65_native_model MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign65_native_model MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_native_core_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_native_domains_65_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_public_full_65.ml";;

(* Native results apply to every encoding of the secret key. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE =
  PURE_REWRITE_RULE[rv32_mldsa65_native_core_full] MLDSA_SIGN65_NATIVE_CORE_FROM_RESPONSE_AND_CHALLENGE;;

let mldsa_sign65_native_wrapper_stmt stmt =
  let op def = fst(strip_comb(lhs(concl(SPEC_ALL def)))) in
  mldsa_sign65_native_model
    (subst[op rv32_mldsa65_native_core_full,op rv32_mldsa65_core_full;
           op rv32_mldsa65_native_extmu_core,op rv32_mldsa65_sign_extmu_core] stmt);;

let mldsa_sign65_native_public wrapper =
  let full = MLDSA_SIGN65_NATIVE_CORE_FROM_RESPONSE_AND_CHALLENGE in
  let response = lhand(concl full) in
  DISCH response (mldsa_signing_public_from_core 72832 (MP full (ASSUME response)) wrapper);;

let MLDSA_SIGN65_NATIVE_EXTMU_CORE  = assuming_proofs (fun () ->
  mldsa_extmu_core_specialization rv32_mldsa65_native_core_full rv32_mldsa65_native_extmu_core);;

let MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_random_sign_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_PURE_MU
         ~sign:rv32_mldsa_native_pure MLDSA_SIGN65_EXEC (layout "mldsa65_signature")
           (layout "mldsa65_signature_internal") 65 rv32_mldsa65_native_core_full)));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign65_native_public
    (mldsa_extmu_full_from_core
      (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      MLDSA_EXTMU_FULL_TAC MLDSA_SIGN65_EXTMU_EXEC (layout "mldsa65_signature_extmu")
        (layout "mldsa65_signature_internal") rv32_mldsa65_native_extmu_core)) MLDSA_SIGN65_NATIVE_EXTMU_CORE));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_prehash_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_PH_RESULT
         MLDSA_SIGN65_PH_EXEC (layout "mldsa65_signature_pre_hash_internal")
           (layout "mldsa65_signature_internal") (layout "mldsa65_prepare_domain_separation_prefix") 65 rv32_mldsa65_native_core_full
    MLDSA_NATIVE_PREPARE_DOMAIN_SEPARATION_PREFIX_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT)));;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_RESPONSE_AND_CHALLENGE  = assuming_proofs (fun () ->
  mldsa_sign65_native_public
    (prove(mldsa_sign65_native_wrapper_stmt MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT,
      mldsa_sign_shake256_tac ~observation:mldsa_sign65_native_model ~result:MLDSA_SIGN65_NATIVE_XOF_RESULT
         MLDSA_SIGN65_XOF_EXEC (layout "mldsa65_signature_pre_hash_shake256")
           (layout "mldsa65_signature_internal") (layout "rodata_mld_get_hash_oid65_oid_map_shake256") 65 rv32_mldsa65_native_core_full
    MLDSA_SIGN65_XOF_OID)));;

