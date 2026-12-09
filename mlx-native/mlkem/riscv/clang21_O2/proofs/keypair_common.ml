(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_derand_contract.ml";;
needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_contracts.ml";;

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_safety_contracts.ml";;

needs "mlkem/riscv/lib/keypair_pack.ml";;

let RV32_KEYPAIR_GOT_TAC = RV32_KEYPAIR_IMAGE_GOT_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS;;
let RV32_KEYPAIR_COPY_TAC = RV32_KEYPAIR_IMAGE_COPY_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
  MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY;;
let RV32_KEYPAIR_PACK_TAC = RV32_KEYPAIR_IMAGE_PACK_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS
  MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY;;

let RV32_KEYPAIR_CONTRACTS_TAC ?(safe=false) extra =
  let witness name label th =
    let v,_ = dest_exists(concl th) in
    X_CHOOSE_THEN (mk_var(name,type_of v)) (LABEL_TAC label) th in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(witness "de" "indcpa" o REWRITE_RULE[if safe then rv32_indcpa_keypair_derand_safe_contract else rv32_indcpa_keypair_derand_full_contract]) THEN
  (if safe then FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP MEMSET_FULL_CONTRACT) else ALL_TAC) THEN
  MAP_EVERY (fun (name,label,th) ->
    FIRST_ASSUM(witness name label o MATCH_MP (SPEC_ALL th)))
    (extra @ ["ce","copy",(if safe then MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE else MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL);
     "he","hash",(if safe then MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_SAFE else MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_FULL)]);;

let RV32_KEYPAIR_FUNCTIONAL_IMPORTS_TAC extra =
  RV32_FUNCTIONAL_IMPORTS_TAC rv32_indcpa_keypair_derand_correct_contract
    (extra @ ["copy",MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT;
              "hash",MLKEM_NATIVE_SHA3_256_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT]) THEN
  REMOVE_THEN "derand" (LABEL_TAC "indcpa");;
