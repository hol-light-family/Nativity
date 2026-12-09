(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_random_spec.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

needs "mlkem/riscv/lib/ek_check.ml";;

(* This is the predicate consumed by enc. The trace is indexed by the
   public key and by addresses. The random message only occurs in the
   memory precondition and in the functional result. *)

let enc_derand_full_stmt level pkbytes ctbytes depth =
  let params = parse_term ("mlkem" ^ string_of_int level) in
  vsubst [params,`params:num#num#num#num#num`; mk_small_numeral(level/256),`k:num`;
          mk_small_numeral(layout("mlkem" ^ string_of_int level ^ "_enc_derand")),`entry:num`;
          mk_small_numeral pkbytes,`pkbytes:num`; mk_small_numeral ctbytes,`ctbytes:num`;
          mk_small_numeral depth,`depth:num`]
   `!mf mc mr ea el ev.
       memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
       rv32_enc_derand_full_contract params k entry pkbytes ctbytes depth mf mc mr ea el ev`;;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  enc_derand_full_stmt 512 800 768 13552;;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  enc_derand_full_stmt 768 1184 1088 19632;;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT =
  enc_derand_full_stmt 1024 1568 1568 26096;;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

(* The former RV32 domain is retained as a distinct, open proposition. *)
let enc_derand_unguarded_stmt =
  subst [`rv32_enc_derand_full_contract_unguarded`,`rv32_enc_derand_full_contract`];;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_UNGUARDED_STMT =
  enc_derand_unguarded_stmt MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_UNGUARDED_STMT =
  enc_derand_unguarded_stmt MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT;;

(* The ELF-wide public statements expose the image and entry PC directly. *)
let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rhs(concl(PURE_REWRITE_CONV[rv32_enc_derand_full_contract] MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;
let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rhs(concl(PURE_REWRITE_CONV[rv32_enc_derand_full_contract] MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;
let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rhs(concl(PURE_REWRITE_CONV[rv32_enc_derand_full_contract] MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT));;
let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
