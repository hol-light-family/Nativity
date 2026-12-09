(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_projection.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_87_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_87_spec.ml";;

let mldsa_signing_public_87_contract vars stochastic body =
  let imports=`memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let req=if stochastic then list_mk_conj(conjuncts imports @ [`randombytes_safety_contract mr ea el ev`]) else imports in
  list_mk_forall(vars,mk_imp(req,body));;

let mldsa_signing_public_87_wrapper stochastic order template =
  let args,b=strip_forall template in
  let by_name name=find (fun v->name_of v=name) args in
  let depth=filter (fun v->mem(name_of v)["depth";"shake_depth"]) args in
  let body=vsubst(map(fun v->(if name_of v="depth" then `112000` else `560`),v) depth) (rand b) in
  mldsa_signing_public_87_contract (map by_name order) stochastic body;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT =
  let body=rhs(concl(REWR_CONV rv32_mldsa87_core_full `rv32_mldsa87_core_full 112000 mf mc rb ea el ev`)) in
  mldsa_signing_public_87_contract [`mc:int32`;`mf:int32`;`rb:int32`;`ea:int32`;`el:num`;`ev:num`] false body;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT =
  mldsa_signing_public_87_wrapper true ["mf";"mc";"mr";"ea";"el";"ev"]
    MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT =
  mldsa_signing_public_87_wrapper true ["mc";"mf";"mr";"ev";"ea";"el"]
    MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT =
  mldsa_signing_public_87_wrapper false ["mf";"mc";"mr";"ea";"el";"ev"]
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT =
  mldsa_signing_public_87_wrapper false ["mf";"mc";"mr";"ea";"el";"ev"]
    MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
  mldsa_signing_public_projection_stmt false MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_JOINT_STMT;;
