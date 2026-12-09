(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

needs "riscv/proofs/consttime.ml";;

let MLDSA_VERIFY_PROJECT_TAC keep_trace full =
  let imports,body = strip_forall(concl full) in
  let contracts,invocation = dest_imp body in
  let args,body = strip_forall invocation in
  let layout,trace = dest_imp body in
  let delta,body = dest_exists trace in
  let e,_ = dest_forall body in
  let th = MP (SPECL args (MP (SPECL imports full) (ASSUME contracts))) (ASSUME layout) in
  MAP_EVERY X_GEN_TAC imports THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC args THEN DISCH_TAC THEN
  MP_TAC th THEN
  DISCH_THEN(X_CHOOSE_THEN delta (fun call ->
    (if keep_trace then EXISTS_TAC delta THEN X_GEN_TAC e
     else MATCH_MP_TAC (ISPEC `read events:riscvstate->(32 address_uarch_event)list` ENSURES_ANY_INITIAL) THEN
          X_GEN_TAC e) THEN
    MATCH_MP_TAC (MATCH_MP ENSURES_MONO_ALL (SPEC e call)) THEN SIMP_TAC[]));;

let MLDSA_VERIFY_READ_MU_BOUND_STMT =
 `!s:riscvstate a:int32. read(memory :> bytes(a,64)) s < 2 EXP 512`;;

let MLDSA_VERIFY_READ_MU_BOUND = assume_spec MLDSA_VERIFY_READ_MU_BOUND_STMT;;

(* Pull the numerical bound on the external digest from the memory read.
   Out-of-range values have an empty machine precondition. *)
let MLDSA_VERIFY_FIPS204_MU_TAC raw condition bound_addr bridge =
  let disch = MLD_FIPS204_DISCHARGE raw in
  let imports,body = strip_forall(concl disch) in
  let contracts,body = dest_imp body in
  let args,body = strip_forall body in
  let layout,_ = dest_imp body in
  let call = MP (SPECL args (MP (SPECL imports disch) (ASSUME contracts))) (ASSUME layout) in
  MAP_EVERY X_GEN_TAC imports THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC args THEN DISCH_TAC THEN
  ASM_CASES_TAC condition THENL
   [ASM_SIMP_TAC[bridge] THEN ACCEPT_TAC call;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:riscvstate` THEN STRIP_TAC THEN
    MP_TAC (SPECL [`s:riscvstate`;bound_addr] MLDSA_VERIFY_READ_MU_BOUND) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];;
