(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_spec.ml";;

(* These variable names in the math proof also name RISC-V registers. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_keypair.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

(* Keep the deterministic machine-code obligation in the antecedent.
   Replace the successful wrapper result by the FIPS-204 key byte lists
   for the same seed, preserving the return status, frame and trace. *)
let mldsa_rv32_keypair_fips204 wrapper bridge =
  let wrapper = MLD_FIPS204_DISCHARGE wrapper in
  let public = rand(snd(strip_forall(concl wrapper))) in
  let run = rand(snd(strip_forall(snd(dest_exists public)))) in
  let post = el 2 (snd(strip_comb run)) in
  let seed,body = dest_exists(rand(snd(dest_abs post))) in
  let bound,result = dest_imp(concl(SPEC seed bridge)) in
  let keygen,pair = dest_eq result in
  let pk,sk = dest_pair pair in
  let at_fips = subst [mk_icomb(`FST`,keygen),pk; mk_icomb(`SND`,keygen),sk] body in
  let eq = prove(mk_forall(seed,mk_eq(body,at_fips)),
    GEN_TAC THEN ASM_CASES_TAC bound THEN ASM_SIMP_TAC[bridge; FST; SND]) in
  PURE_REWRITE_RULE [eq] wrapper;;

let MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_COMPOSE_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_fips204
  MLDSA_NATIVE_KEYPAIR_44_CLANG21_O2_COMPOSE MLD_FIPS204_KEYPAIR_44);;

let MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_COMPOSE_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_fips204
  MLDSA_NATIVE_KEYPAIR_65_CLANG21_O2_COMPOSE MLD_FIPS204_KEYPAIR_65);;

let MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_COMPOSE_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_fips204
  MLDSA_NATIVE_KEYPAIR_87_CLANG21_O2_COMPOSE MLD_FIPS204_KEYPAIR_87);;

needs "mldsa/riscv/clang21_O2/proofs/keypair_seed_expand_spec.ml";;

(* The bytes written by the machine are the FIPS 204 hash of the actual
   seed followed by the single-byte row and column counts. *)
let mldsa_rv32_keypair_seed_expand_fips k l th =
  let m = `m:int256` in
  let seed = list_mk_icomb "val" [m] in
  let bridge = SPECL [mk_small_numeral k;mk_small_numeral l;seed] MLD_FIPS204_KEYPAIR_SEEDBUF in
  let bound = CONV_RULE (DEPTH_CONV DIMINDEX_CONV) (ISPEC m VAL_BOUND) in
  let eq = MATCH_MP bridge (prove(lhand(concl bridge),REWRITE_TAC[bound] THEN CONV_TAC NUM_REDUCE_CONV)) in
  PURE_REWRITE_RULE[GEN m eq] th;;

let MLDSA44_KEYPAIR_INTERNAL_SEED_EXPANSION_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand_fips
  4 4 MLDSA44_KEYPAIR_INTERNAL_SEED_EXPANSION);;

let MLDSA65_KEYPAIR_INTERNAL_SEED_EXPANSION_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand_fips
  6 5 MLDSA65_KEYPAIR_INTERNAL_SEED_EXPANSION);;

let MLDSA87_KEYPAIR_INTERNAL_SEED_EXPANSION_FIPS204  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_seed_expand_fips
  8 7 MLDSA87_KEYPAIR_INTERNAL_SEED_EXPANSION);;
