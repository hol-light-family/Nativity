(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_shake256_spec.ml";;

let mldsa_signing_public_from_core depth core_result wrapper =
  let args,_ = strip_forall(concl wrapper) in
  let replace v = match name_of v with
    | "depth" -> mk_small_numeral depth | "shake_depth" -> `560` | _ -> v in
  let call = SPECL (map replace args) wrapper in
  let core,additional = dest_conj(lhand(concl call)) in
  let bridge = PART_MATCH rand core_result core in
  let requires = conjuncts(lhand(concl bridge)) @
    filter (fun t -> name_of(fst(strip_comb t)) = "randombytes_safety_contract") (conjuncts additional) in
  let premise = list_mk_conj requires in
  let facts = CONJUNCTS(ASSUME premise) in
  let rec supply t =
    if is_conj t then let a,b=dest_conj t in CONJ (supply a) (supply b)
    else if aconv t core then MP bridge (supply(lhand(concl bridge)))
    else if name_of(fst(strip_comb t)) = "rv32_mldsa_shake256_64_full" then
      let hash = PART_MATCH rand MLDSA_NATIVE_SIGNING_SHAKE256_64_CLANG21_O2_IMAGE_SUBROUTINE_FULL t in
      MP hash (supply(lhand(concl hash)))
    else find (fun h -> aconv(concl h) t) facts in
  GENL (filter (fun v -> replace v = v) args) (DISCH premise (MP call (supply(lhand(concl call)))));;
