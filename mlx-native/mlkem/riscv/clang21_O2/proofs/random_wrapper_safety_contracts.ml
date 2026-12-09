(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_contract.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_random_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_stmt.ml";;
needs "mlkem/riscv/lib/memcpy32.ml";;

needs "mlkem/riscv/lib/random_wrapper_imports.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_k4_spec.ml";;

(* Preserve the value needed to identify each public branch or seed.
   The SHA3, packing and noise outputs do not otherwise enter the trace. *)
let rv32_indcpa_keypair_derand_safe_contract =
  rv32_api_safe_definition "rv32_indcpa_keypair_derand_safe_contract"
    rv32_indcpa_keypair_derand_full_contract [] (fun _ q -> [hd q;el 1 q;el 4 q;last q]);;

let rv32_enc_derand_safe_contract =
  rv32_api_safe_definition "rv32_enc_derand_safe_contract" rv32_enc_derand_full_contract
    [`m:byte list`] (fun _ q -> [hd q;el 1 q;last q]);;

let RV32_SAFE_IMPORT_STMT select stmt =
  let outer,b = strip_forall stmt in let lib,ex = dest_imp b in
  let calls = subst[`rv32_enc_derand_safe_contract`,`rv32_enc_derand_full_contract`;
                    `rv32_indcpa_keypair_derand_safe_contract`,`rv32_indcpa_keypair_derand_full_contract`;
                    `memcpy_safety_contract`,`memcpy_full_contract`] lib in
  list_mk_forall(outer,mk_imp(calls,select ex));;

(* The return address identifies the copy within the relocated image.
   K3 also uses memcpy to stage three seeds consumed by the sampler. *)
let rv32_keypair_seed_copies k =
  let sites = match k with
    | 2 -> [0x8af8] | 3 -> [0xb9cc;0xb9e0;0xb9f4;0xbeec] | 4 -> [0x35dc] | _ -> fail() in
  mk_forall(`pc:num`,mk_imp(`aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32`,
    list_mk_conj(map(fun ret -> vsubst[mk_small_numeral ret,`ret:num`]
      `memcpy32_at_contract (word(pc+ret)) mc ea el ev`) sites)));;

let RV32_KEYPAIR_SAFE_REFERENCE k full =
  let xs,b = strip_forall full in let calls,target = dest_imp b in
  let lib = map (subst[`memcpy_safety_contract`,`memcpy_full_contract`]) (conjuncts calls) in
  let mk stmt = list_mk_forall(xs,mk_imp(stmt,subst[
    `rv32_indcpa_keypair_derand_safe_contract`,`rv32_indcpa_keypair_derand_full_contract`] target)) in
  mk(list_mk_conj lib),mk(mk_conj(list_mk_conj lib,rv32_keypair_seed_copies k));;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT =
  RV32_KEYPAIR_SAFE_REFERENCE 2 MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT =
  RV32_KEYPAIR_SAFE_REFERENCE 3 MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_REFERENCE_STMT,
    MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_SEED_COPIES_STMT =
  RV32_KEYPAIR_SAFE_REFERENCE 4 MLKEM_NATIVE_INDCPA_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
