(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE_PATHS  =
  map mldsa_sign44_response_path (0--13);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE  =
  let tag=`tag:num` in
  let cases=ARITH_RULE(mk_imp(`tag<=13`,list_mk_disj(map(fun n->mk_eq(tag,mk_small_numeral n)) (0--13)))) in
  prove(mk_forall(tag,mk_imp(`tag<=13`,mldsa_sign44_response_stmt)),GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP cases) THEN
    FIRST(map ACCEPT_TAC MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_RESPONSE_PATHS));;
