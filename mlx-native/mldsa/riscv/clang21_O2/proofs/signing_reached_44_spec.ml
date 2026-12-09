(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_reject_order_44_spec.ml";;

(* The declassification masks all entries after the first success.
   Its first public success and the deterministic model's first success
   therefore select the same index. *)
let MLDSA_SIGN44_COUNT_FROM_RELEASE_STMT =
 `!R D. let hit = \i. i<16382 /\ R i=13 in
    let count=if ?i. hit i then SUC(minimal i. hit i) else 16382 in
    (!i. FST(SND(D i))=if i<count then R i else 0) ==> SUC(rv32_mldsa44_last D)=count`;;

let MLDSA_SIGN44_COUNT_FROM_RELEASE = assume_spec MLDSA_SIGN44_COUNT_FROM_RELEASE_STMT;;

let mldsa_sign44_nattempts = `mld_sign_nattempts 4 4 mld_polyeta_unpack_2 96 32 39 mld_poly_uniform_gamma1_17
  130994 95154 95232 (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 mld_poly_decompose_lo_88
  mld_polyvec_make_hint_88 80 16382`;;

let MLDSA_SIGN44_NATTEMPTS_STMT =
 vsubst[mldsa_sign44_nattempts,`natt:(num->byte)->num->num->num`]
   `!sk mu rnd. SUC(rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd))=natt sk mu rnd`;;

let MLDSA_SIGN44_NATTEMPTS = assume_spec MLDSA_SIGN44_NATTEMPTS_STMT;;

(* Specialize the shared signing model to the live attempt's operands. *)
let mldsa_sign44_model sk mu rnd n =
  let key=mk_abs(`i:num`,mk_comb(sk,mk_comb(mk_comb(`(+):num->num->num`,`32`),`i:num`))) in
  let seed=list_mk_comb(`mld_sign_rhoprime`,[key;rnd;mu]) in
  let ntt x=mk_comb(`mld_polyvec_map mld_poly_ntt`,x) in
  let mat=mk_comb(`mld_polyvec_matrix_expand 4`,mk_comb(`mld_sk_rho`,sk))
  and s1=ntt(mk_comb(`mld_sk_s1 mld_polyeta_unpack_2 96`,sk))
  and s2=ntt(mk_comb(`mld_sk_s2 4 mld_polyeta_unpack_2 96`,sk))
  and t0=ntt(mk_comb(`mld_sk_t0 4 4 96`,sk)) in
  let args=[mat;s1;s2;t0;mu;seed;mk_comb(`(*)(4):num->num`,n)] in
  let declass=list_mk_comb(`mld_sign_attempt_declass 4 4 32 39 mld_poly_uniform_gamma1_17 130994 95154 95232
    (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 mld_poly_decompose_lo_88 mld_polyvec_make_hint_88 80`,args) in
  let signature=list_mk_comb(`mld_sign_attempt_sig 4 4 32 39 mld_poly_uniform_gamma1_17 mld_polyz_pack_17 576
    (mld_polyw1_pack_88 o mld_poly_decompose_hi_88) 192 mld_poly_decompose_lo_88 mld_polyvec_make_hint_88 80`,args) in
  mat,s1,s2,t0,seed,declass,signature;;

let MLDSA_SIGN44_REACHED_RELEASE,MLDSA_SIGN44_LAST_SIGNATURE  = assuming_proofs (fun () ->
  let _,_,_,_,_,rel,sigbytes=mldsa_sign44_model `sk:num->byte` `mu:num` `rnd:num` `i:num` in
  let subst tm=list_mk_forall([`sk:num->byte`;`mu:num`;`rnd:num`;`i:num`],
    vsubst[rel,`rel:num#num#(num->int32)#(num->byte)`;sigbytes,`sigbytes:num->byte`] tm) in
  prove(subst `i<=rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd) ==>
       mld_sign_declass_44 sk mu rnd i=rel`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[mld_sign_declass_44] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [mld_sign_declass] THEN
    ASM_SIMP_TAC[GSYM MLDSA_SIGN44_NATTEMPTS;LT_SUC_LE]),
  prove(subst `i=rv32_mldsa44_last (mld_sign_declass_44 sk mu rnd) /\ mld_sign_ok_44 sk mu rnd ==>
      mld_sign_sig_44 sk mu rnd=sigbytes`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sign_sig_44;mld_sign_sig;GSYM mld_sign_ok_44;GSYM MLDSA_SIGN44_NATTEMPTS;
                                       ARITH_RULE `SUC i-1=i`] THEN ASM_REWRITE_TAC[]));;
