(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_hash_pack_spec.ml";;

let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_sample.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

(* Instantiate the machine's packed input by the encoded public key.
   The length is the public key length for this parameter set. *)
let mldsa_rv32_keypair_tr_fips len th =
  let msg=`msg:byte list` and size=mk_small_numeral len in
  let length_eq=mk_eq(mk_comb(`LENGTH:byte list->num`,msg),size) in
  let digest=prove(mk_imp(length_eq,vsubst[size,`len:num`] `list_of_seq(mld_shake256_byte len (num_of_bytelist msg)) 64=mldsa_h msg 64`),
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[mldsa_h] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL[`LENGTH(msg:byte list)`;`num_of_bytelist msg`] MLD_FIPS204_SHAKE256_BYTE) THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST;EXP_MULT;ARITH_RULE `2 EXP 8=256`;NUM_OF_BYTELIST_BOUND]) in
  let imports,external_h=strip_forall(concl th) in
  let ext=UNDISCH(SPECL imports th) in let args,_=strip_forall(concl ext) in
  let layout=UNDISCH(SPECL args ext) in let witness,body=dest_exists(concl layout) in
  let e=`e:(32 address_uarch_event)list` and mr=`mr:int32` and rho=`rho:num` and key=`key:num` in
  let call=SPECL[e;mr;`num_of_bytelist msg`;rho;key](ASSUME body) in
  let packed=PURE_REWRITE_RULE[UNDISCH digest] call in
  let checked=GENL[e;mr;msg;rho;key] (DISCH length_eq packed) in
  let result=CHOOSE(witness,layout)(EXISTS(mk_exists(witness,concl checked),witness) checked) in
  GENL imports (DISCH(lhand external_h) (GENL args (DISCH(lhand(concl(SPECL args ext))) result)));;

let MLDSA44_KEYPAIR_HASH_PACK_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_tr_fips 1312 MLDSA44_KEYPAIR_HASH_PACK);;

let MLDSA65_KEYPAIR_HASH_PACK_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_tr_fips 1952 MLDSA65_KEYPAIR_HASH_PACK);;

let MLDSA87_KEYPAIR_HASH_PACK_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_tr_fips 2592 MLDSA87_KEYPAIR_HASH_PACK);;
