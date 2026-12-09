(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)



needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_random_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_contract.ml";;

needs "mlkem/riscv/lib/random_wrapper_imports.ml";;

let rv32_enc_derand_correct_contract =
  rv32_correct_contract "rv32_enc_derand_correct_contract" rv32_enc_derand_full_contract;;

let rv32_indcpa_keypair_derand_correct_contract =
  rv32_correct_contract "rv32_indcpa_keypair_derand_correct_contract" rv32_indcpa_keypair_derand_full_contract;;

let RV32_FUNCTIONAL_IMPORT_STMT stmt =
  let outer,b = strip_forall stmt in let calls,ex = dest_imp b in
  let funcs = subst[`rv32_enc_derand_correct_contract`,`rv32_enc_derand_full_contract`;
    `rv32_indcpa_keypair_derand_correct_contract`,`rv32_indcpa_keypair_derand_full_contract`;
    `memcpy_contract`,`memcpy_full_contract`;`memset_contract`,`memset_full_contract`;
    `randombytes_contract`,`randombytes_safety_contract`] calls in
  list_mk_forall(outer,mk_imp(funcs,rv32_wrapper_observation false ex));;
