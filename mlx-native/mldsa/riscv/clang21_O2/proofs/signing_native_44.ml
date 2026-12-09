(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_fips204_public_44.ml";;

(* Native decoding accepts every secret-key encoding. Use the executable
   arithmetic model for this domain, including encodings outside FIPS 204's
   S2 coefficient range. *)
let rv32_mldsa44_native_mu = new_definition
 `rv32_mldsa44_native_mu (skl:byte list) (mul:byte list) (rndl:byte list) =
    let key=(\i. EL i skl) in let mu=num_of_bytelist mul in let rnd=num_of_bytelist rndl in
    if mld_sign_ok_44 key mu rnd then
      MLDSA_Sign_Success(list_of_seq (mld_sign_sig_44 key mu rnd) 2420)
    else MLDSA_Sign_Error_OutOfAttempts`;;

let rv32_mldsa44_native_sign = new_definition
 `rv32_mldsa44_native_sign skl ml cl rndl =
    if 255 < LENGTH cl then MLDSA_Sign_Error_BadContext else
    rv32_mldsa44_native_mu skl (rv32_mldsa_mu (word 0) skl ml (CONS (word 0) (CONS (word(LENGTH cl)) cl))) rndl`;;

let rv32_mldsa44_native_prehash = new_definition
 `rv32_mldsa44_native_prehash skl oid ph cl rndl =
    if 255 < LENGTH cl then MLDSA_Sign_Error_BadContext else
    rv32_mldsa44_native_mu skl
      (rv32_mldsa_mu (word 0) skl (APPEND (CONS (word 1) (CONS (word(LENGTH cl)) cl)) (APPEND oid ph)) []) rndl`;;

let mldsa_sign44_native_model tm =
  let replace=[`\(p:mldsa_params) (limit:num option). rv32_mldsa44_native_mu`,`mldsa_sign_mu`;
               `\(p:mldsa_params) (limit:num option). rv32_mldsa44_native_sign`,`mldsa_sign`;
               `\(p:mldsa_params) (limit:num option). rv32_mldsa44_native_prehash`,`hash_mldsa_sign`] in
  let canonical=`!n. n<1024 ==> mldsa_field 3 (mldsa_slice 512 384 skl) n <= &4` in
  let rec transform t=if aconv t canonical then `T`
    else if is_abs t then let v,b=dest_abs t in mk_abs(v,transform b)
    else if is_comb t then mk_comb(transform(rator t),transform(rand t))
    else try rev_assoc t replace with Failure _->t in
  rhs(concl(DEPTH_CONV BETA_CONV (transform tm)));;

let mldsa_sign44_native_core_definition name core =
  let eq=concl(SPEC_ALL core) in let old,args=strip_comb(lhs eq) in
  let op=try mk_mconst(name,type_of old) with Failure _->mk_var(name,type_of old) in
  new_definition(mk_eq(list_mk_comb(op,args),mldsa_sign44_native_model(rhs eq)));;

let rv32_mldsa44_native_core_full =
  mldsa_sign44_native_core_definition "rv32_mldsa44_native_core_full" rv32_mldsa44_core_full;;

let rv32_mldsa44_native_extmu_core =
  mldsa_sign44_native_core_definition "rv32_mldsa44_native_extmu_core" rv32_mldsa44_sign_extmu_core;;
