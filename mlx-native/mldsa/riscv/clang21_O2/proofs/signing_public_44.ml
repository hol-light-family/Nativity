(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_core_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/prepare_domain_separation_prefix_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_44_spec.ml";;

(* Replace the opaque deterministic callee by its three pending
   machine-code segments, joined by the checked rejection loop. Keep
   every external call and the one-shot hash antecedent as stated. *)
let mldsa_signing_from_stages contract wrapper =
  let vars,_ = strip_forall(concl wrapper) in
  let call = SPECL vars wrapper in
  let original = lhand(concl call) in
  let name = name_of(fst(strip_comb(rand(concl(SPEC_ALL contract))))) in
  let core = find_term (fun t -> name_of(fst(strip_comb t)) = name &&
                                type_of t = bool_ty) original in
  let bridge = PART_MATCH rand contract core in
  let pending = lhand(concl bridge) in
  let premise = subst[pending,core] original in
  let th = ASSUME premise in
  let callee = MP bridge (find (fun h -> aconv(concl h) pending) (CONJUNCTS th)) in
  let rec requirement tm =
    if aconv tm core then callee else if is_conj tm then
      let a,b = dest_conj tm in CONJ (requirement a) (requirement b)
    else find (fun h -> aconv(concl h) tm) (CONJUNCTS th) in
  (GENL vars (DISCH premise (MP call (requirement original))));;

let mldsa44_signing_from_stages =
  mldsa_signing_from_stages MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CORE_FROM_STAGES;;

let MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa44_signing_from_stages MLDSA_NATIVE_SIGNATURE_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa44_signing_from_stages MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_FULL;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa44_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;

let MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_FROM_STAGES =
  mldsa44_signing_from_stages MLDSA_NATIVE_SIGNATURE_PRE_HASH_SHAKE256_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;
