(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_rho.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_entry_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_matrix_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_noise_large_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_k3_sites_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_body_k3_spec.ml";;

let RV32_INDCPA_NOISE_K3_SAFE = assuming_proofs (fun () -> RV32_INDCPA_NOISE_LARGE_RULE ~safe:true 3
  MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;

(* The generator uses the three seed-staging calls. Packing the public
   key uses the fourth call later, after matrix generation has returned. *)
let RV32_INDCPA_MATRIX_K3_SITES_PROOF () =
  let stage = RV32_INDCPA_MATRIX_K3_RULE
    MLKEM_NATIVE_GEN_MATRIX_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_AT_SEED_COPIES in
  let xs,imp = strip_forall(concl stage) in
  let memset,matrix_sites = dest_conj(lhand imp) in
  let sites = rv32_keypair_seed_copies 3 in
  let lib = mk_conj(mk_conj(memset,`memcpy_safety_contract mc ea el ev`),sites) in
  let h = ASSUME lib in
  let pc,b = dest_forall matrix_sites in
  let guard,required = dest_imp b in
  let available = CONJUNCTS(MP(SPEC pc (CONJUNCT2 h)) (ASSUME guard)) in
  let selected = map (fun q -> find (aconv q o concl) available) (conjuncts required) in
  let matrix = GEN pc (DISCH guard (end_itlist CONJ selected)) in
  GENL xs (DISCH lib (MP(SPECL xs stage) (CONJ (CONJUNCT1(CONJUNCT1 h)) matrix)));;

let RV32_INDCPA_MATRIX_K3_SITES = assuming_proofs RV32_INDCPA_MATRIX_K3_SITES_PROOF;;

let RV32_KEYPAIR_BODY_RHO_K3_PROOF () = RV32_KEYPAIR_BODY_RHO_RULE 3
  (concl RV32_INDCPA_KEYPAIR_BODY_K3) MLKEM768_INDCPA_KEYPAIR_HASH_FULL
  RV32_INDCPA_MATRIX_K3_SITES RV32_INDCPA_NOISE_K3_SAFE RV32_KEYPAIR_CORE_COPY_SITES_K3
  RV32_INDCPA_KEYPAIR_WIPES_K3;;

let RV32_KEYPAIR_BODY_RHO_K3 = assuming_proofs RV32_KEYPAIR_BODY_RHO_K3_PROOF;;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES = assuming_proofs (fun () ->
  RV32_INDCPA_KEYPAIR_ENTRY_RULE ~safe:true 3 10208 3648 19 14
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT RV32_KEYPAIR_BODY_RHO_K3);;
