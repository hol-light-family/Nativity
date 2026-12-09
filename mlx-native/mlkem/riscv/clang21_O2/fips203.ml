(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The API functions of mlkem-native in the RV32IM clang 21 -O2 image,       *)
(* without the hypothesis that SampleNTT terminates. The CORRECT and SAFE    *)
(* theorems of the key generation, encapsulation and decapsulation functions *)
(* assume that SampleNTT finds 256 coefficients for each entry of the matrix *)
(* (mlkem_samplentt_terminates), which holds for all their seeds             *)
(* (spec/fips203/properties/terminates.ml). For each such function and       *)
(* parameter set, ..._IMAGE_SUBROUTINE_FIPS203 is its CORRECT theorem and    *)
(* ..._IMAGE_SUBROUTINE_SAFE_FIPS203 its SAFE theorem with that hypothesis   *)
(* discharged by MLKEM_FIPS203_DISCHARGE                                     *)
(* (mlkem/lib/mlkem_native_fips203_terminates.ml); they assume only the      *)
(* contracts that those theorems assume.                                     *)
(*                                                                           *)
(* For check_pk and check_sk, ..._IMAGE_SUBROUTINE_FIPS203 is the CORRECT    *)
(* theorem stated with the input checks of FIPS 203 on the key as a byte     *)
(* string, mlkem_ek_check for check_pk and mlkem_decaps_check for check_sk,  *)
(* by MLKEM_CHECK_PK_FIPS203 and MLKEM_CHECK_SK_FIPS203                      *)
(* (mlkem/lib/mlkem_native_fips203_checks.ml). Their CORRECT theorems have   *)
(* no hypothesis on SampleNTT, and their theorems of constant time and       *)
(* memory safety are the SAFE and FULL theorems of their spec files.         *)
(* ========================================================================= *)

needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_sk_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_sk_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/keypair_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_derand_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/enc_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_sk_k4_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203_terminates.ml";;
needs "mlkem/lib/mlkem_native_fips203_checks.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-512.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K2_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-768.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K3_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-1024.                                                              *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_KEYPAIR_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_FIPS203_DISCHARGE
   MLKEM_NATIVE_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;;
