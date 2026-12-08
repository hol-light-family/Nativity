(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The key generation, encapsulation and decapsulation functions of the      *)
(* ML-KEM API in x86_64 AVX-512 assembly (mlkem/x86/asm_avx512) under        *)
(* the names that the builds of mlkem-native's compiled C give their final   *)
(* theorems. There, ..._IMAGE_SUBROUTINE_FIPS203 and                         *)
(* ..._IMAGE_SUBROUTINE_SAFE_FIPS203 are the CORRECT and SAFE theorems with  *)
(* the hypothesis that SampleNTT terminates discharged (see their            *)
(* fips203.ml). Those of the assembly have no such hypothesis, which their   *)
(* proofs discharge (MLKEM_SAMPLENTT_TERMINATES_TAC), so here they are the   *)
(* CORRECT and SAFE theorems themselves; with them every build has its final *)
(* theorems under the same names. (The assembly has no randomized keypair    *)
(* and enc.)                                                                 *)
(*                                                                           *)
(* For check_pk and check_sk, ..._IMAGE_SUBROUTINE_FIPS203 is the CORRECT    *)
(* theorem stated with the input checks of FIPS 203 on the key as a byte     *)
(* string, mlkem_ek_check for check_pk and mlkem_decaps_check for check_sk,  *)
(* by MLKEM_CHECK_PK_FIPS203 and MLKEM_CHECK_SK_FIPS203                      *)
(* (mlkem/lib/mlkem_native_fips203_checks.ml), as in the other builds. Their *)
(* theorems of constant time and memory safety are the SAFE theorems of      *)
(* their spec files.                                                         *)
(* ========================================================================= *)

needs "lib/x86/relative.ml";;
needs "mlkem/x86/asm_avx512/proofs/keypair_derand_k2_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/enc_derand_k2_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/dec_k2_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_pk_k2_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_sk_k2_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/keypair_derand_k3_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/enc_derand_k3_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/dec_k3_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_pk_k3_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_sk_k3_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/keypair_derand_k4_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/enc_derand_k4_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/dec_k4_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_pk_k4_spec.ml";;
needs "mlkem/x86/asm_avx512/proofs/check_sk_k4_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203_checks.ml";;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-512.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K2_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_DEC_K2_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_DEC_K2_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K2_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K2_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K2_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K2_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-768.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K3_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_DEC_K3_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_DEC_K3_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K3_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K3_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K3_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K3_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* ML-KEM-1024.                                                              *)
(* ------------------------------------------------------------------------- *)

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_KEYPAIR_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_KEYPAIR_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_ENC_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_ENC_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_ENC_DERAND_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_DEC_K4_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_NATIVE_DEC_K4_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_DEC_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE_FIPS203 =
  MLKEM_NATIVE_DEC_K4_ASM_AVX512_IMAGE_SUBROUTINE_SAFE;;

let MLKEM_NATIVE_CHECK_PK_K4_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_PK_FIPS203
   MLKEM_NATIVE_CHECK_PK_K4_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;

let MLKEM_NATIVE_CHECK_SK_K4_ASM_AVX512_IMAGE_SUBROUTINE_FIPS203 =
  MLKEM_CHECK_SK_FIPS203
   MLKEM_NATIVE_CHECK_SK_K4_ASM_AVX512_IMAGE_SUBROUTINE_CORRECT;;
