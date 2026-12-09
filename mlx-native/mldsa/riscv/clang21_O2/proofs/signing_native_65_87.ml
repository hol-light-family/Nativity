(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_87_spec.ml";;

let rv32_mldsa_native_sign_mu = new_definition
 `rv32_mldsa_native_sign_mu ok signature size (skl:byte list) (mul:byte list) (rndl:byte list) =
    let sk=(\i. EL i skl) in let mu=num_of_bytelist mul in let rnd=num_of_bytelist rndl in
    if ok sk mu rnd then MLDSA_Sign_Success(list_of_seq(signature sk mu rnd) size)
    else MLDSA_Sign_Error_OutOfAttempts`;;

let rv32_mldsa_native_pure = new_definition
 `rv32_mldsa_native_pure (f:byte list->byte list->byte list->mldsa_sign_result) skl ml cl rndl =
    if 255<LENGTH cl then MLDSA_Sign_Error_BadContext else
      f skl (rv32_mldsa_mu (word 0) skl ml (CONS (word 0) (CONS (word(LENGTH cl)) cl))) rndl`;;

let rv32_mldsa_native_prehash = new_definition
 `rv32_mldsa_native_prehash (f:byte list->byte list->byte list->mldsa_sign_result) skl oid ph cl rndl =
    if 255<LENGTH cl then MLDSA_Sign_Error_BadContext else
      f skl (rv32_mldsa_mu (word 0) skl (APPEND (CONS (word 1) (CONS (word(LENGTH cl)) cl)) (APPEND oid ph)) []) rndl`;;

let mldsa_sign_wide_native_mu ok signature size =
  list_mk_icomb "rv32_mldsa_native_sign_mu" [lhs(concl ok);lhs(concl signature);mk_small_numeral size];;

let mldsa_sign_wide_native_model level f =
  let replace old body = list_mk_abs([`p:mldsa_params`;`limit:num option`],body),old in
  let mappings=[replace `mldsa_sign_mu` f;replace `mldsa_sign` (list_mk_icomb "rv32_mldsa_native_pure" [f]);
                replace `hash_mldsa_sign` (list_mk_icomb "rv32_mldsa_native_prehash" [f])] in
  let guard=rhs(concl(BETA_CONV(mk_comb(rev_assoc `s2_ok:byte list->bool` (mldsa_signing_model level),`skl:byte list`)))) in
  let rec transform t=if aconv t guard then `T`
    else if is_abs t then let v,b=dest_abs t in mk_abs(v,transform b)
    else if is_comb t then mk_comb(transform(rator t),transform(rand t))
    else try rev_assoc t mappings with Failure _->t in
  fun t->rhs(concl(DEPTH_CONV BETA_CONV(transform t)));;

let mldsa_sign65_native_mu = mldsa_sign_wide_native_mu mld_sign_ok_65 mld_sign_sig_65 3309;;

let mldsa_sign87_native_mu = mldsa_sign_wide_native_mu mld_sign_ok_87 mld_sign_sig_87 4627;;

let mldsa_sign65_native_model = mldsa_sign_wide_native_model 65 mldsa_sign65_native_mu;;

let mldsa_sign87_native_model = mldsa_sign_wide_native_model 87 mldsa_sign87_native_mu;;

let mldsa_sign_wide_native_core name model def =
  let eq=concl(SPEC_ALL def) in let old,args=strip_comb(lhs eq) in
  let op=try mk_mconst(name,type_of old) with Failure _->mk_var(name,type_of old) in
  new_definition(mk_eq(list_mk_comb(op,args),model(rhs eq)));;

let rv32_mldsa65_native_core_full = mldsa_sign_wide_native_core "rv32_mldsa65_native_core_full" mldsa_sign65_native_model rv32_mldsa65_core_full;;

let rv32_mldsa87_native_core_full = mldsa_sign_wide_native_core "rv32_mldsa87_native_core_full" mldsa_sign87_native_model rv32_mldsa87_core_full;;

let rv32_mldsa65_native_extmu_core = mldsa_sign_wide_native_core "rv32_mldsa65_native_extmu_core" mldsa_sign65_native_model rv32_mldsa65_sign_extmu_core;;

let rv32_mldsa87_native_extmu_core = mldsa_sign_wide_native_core "rv32_mldsa87_native_extmu_core" mldsa_sign87_native_model rv32_mldsa87_sign_extmu_core;;
