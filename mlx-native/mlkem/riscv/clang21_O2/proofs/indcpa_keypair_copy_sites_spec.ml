(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_safety_contracts.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_core_rho_spec.ml";;

(* Each image page supplies its own import witnesses. Select the witness
   using the public relocation, then use it for every state on that page. *)
let RV32_KEYPAIR_COPY_SITE_RULE k last block =
  let xs,b = strip_forall(concl block) in let ext,ex = dest_imp b in
  let f,all = dest_exists ex in let vs,i = strip_forall all in let req,ens = dest_imp i in
  let pc = `pc:num` and ret = vsubst[mk_small_numeral last,`last:num`] `word(pc+last):int32` in
  let sites = rv32_keypair_seed_copies k in let pcb,si = dest_forall sites in
  let guard = vsubst[pc,pcb] (lhand si) in
  let hs = ASSUME sites in
  let site = find (fun th -> aconv(concl th) (vsubst[ret,hd xs] ext)) (CONJUNCTS(MP(SPEC pc hs) (ASSUME guard))) in
  let per_pc = GEN pc (DISCH guard (MP(SPECL(ret::tl xs) block) site)) in
  let choose = REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM] per_pc in
  let g = mk_var("copy_trace",type_of(fst(dest_exists(concl choose)))) in
  let trace_args = [`sp:int32`;`pk:int32`;`sk:int32`;pc] in
  let witness = list_mk_abs(trace_args,list_mk_comb(g,pc::trace_args)) in
  let target = list_mk_forall(tl xs,mk_imp(sites,mk_exists(f,list_mk_forall(vs,mk_imp(rand req,ens))))) in
  prove(target,MAP_EVERY X_GEN_TAC (tl xs) THEN DISCH_THEN(fun h ->
    X_CHOOSE_THEN g (LABEL_TAC "copy") (PROVE_HYP h choose)) THEN
    EXISTS_TAC witness THEN MAP_EVERY X_GEN_TAC vs THEN STRIP_TAC THEN
    REMOVE_THEN "copy" (fun h -> MP_TAC(SPEC pc h)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_RULE `2 EXP 32 = 4294967296`];DISCH_THEN(MP_TAC o SPECL vs)] THEN
    ASM_REWRITE_TAC[]);;

let RV32_KEYPAIR_CORE_COPY_SITES_K2 = assuming_proofs (fun () ->
  RV32_KEYPAIR_COPY_SITE_RULE 2 0x8af8 RV32_KEYPAIR_CORE_RHO_K2);;

let RV32_KEYPAIR_CORE_COPY_SITES_K3 = assuming_proofs (fun () ->
  RV32_KEYPAIR_COPY_SITE_RULE 3 0xbeec RV32_KEYPAIR_CORE_RHO_K3);;

let RV32_KEYPAIR_CORE_COPY_SITES_K4 = assuming_proofs (fun () ->
  RV32_KEYPAIR_COPY_SITE_RULE 4 0x35dc RV32_KEYPAIR_CORE_RHO_K4);;
