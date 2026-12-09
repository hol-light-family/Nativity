(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_44.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign44_native_model MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign44_native_model MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign44_native_model MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign44_native_model MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
  mldsa_sign44_native_model MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa_signing_public_projection_stmt true MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/signing_native_core_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_native_domains_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_projection.ml";;

let mldsa_sign44_native_wrapper_template template =
  let c th=fst(strip_comb(lhs(concl(SPEC_ALL th)))) in
  mldsa_sign44_native_model(subst[c rv32_mldsa44_native_core_full,c rv32_mldsa44_core_full;
    c rv32_mldsa44_native_extmu_core,c rv32_mldsa44_sign_extmu_core] template);;

let MLDSA_SIGN44_NATIVE_EXTMU_CORE  = assuming_proofs (fun () ->
  mldsa_extmu_core_specialization rv32_mldsa44_native_core_full rv32_mldsa44_native_extmu_core);;

let mldsa_sign44_native_public stmt wrapper =
  let vars,goal=strip_forall stmt in let premises,_=dest_imp goal in
  let facts=CONJUNCTS(ASSUME premises) in
  let params,_=strip_forall(concl wrapper) in
  let fill v=match name_of v with "depth" -> `49248` | "shake_depth" -> `560` | _ -> v in
  let run=SPECL(map fill params) wrapper in
  let rec supply t=if is_conj t then let a,b=dest_conj t in CONJ(supply a)(supply b)
    else try find(fun h->aconv(concl h)t) facts with Failure _->
      let bridge=tryfind(fun h->PART_MATCH rand h t)
        [MLDSA_SIGN44_NATIVE_CORE;MLDSA_SIGN44_NATIVE_EXTMU_CORE;
         MLDSA_NATIVE_SIGNING_SHAKE256_64_CLANG21_O2_IMAGE_SUBROUTINE_FULL] in
      MP bridge (supply(lhand(concl bridge))) in
  let th=GENL vars (DISCH premises (MP run (supply(lhand(concl run))))) in
  if aconv stmt (concl th) then th else failwith "native signing statement";;

