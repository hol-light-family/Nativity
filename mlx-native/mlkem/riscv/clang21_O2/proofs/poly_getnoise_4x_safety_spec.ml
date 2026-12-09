(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_body_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_cbd_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_seed_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_tags_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_getnoise_4x_rule.ml";;

let MLKEM512_NOISE4_TAGS_SAFE = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE ~safe:true "mlkem512_poly_getnoise_eta1_4x" false 192);;
let MLKEM768_NOISE4_TAGS_SAFE = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE ~safe:true "mlkem768_poly_getnoise_eta1_4x" false 128);;
let MLKEM1024_NOISE4_TAGS_SAFE = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE ~safe:true "mlkem1024_poly_getnoise_eta1_4x" false 128);;
let MLKEM512_NOISE1122_TAGS_SAFE = assuming_proofs (fun () -> RV32_NOISE_TAGS_RULE ~safe:true "mlkem512_poly_getnoise_eta1122_4x" true 192);;

let MLKEM512_NOISE4_BODY_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem512_poly_getnoise_eta1_4x" 192 false false
  MLKEM512_NOISE4_TAGS_SAFE MLKEM512_NOISE4_CBD);;

let MLKEM512_NOISE4_BODY_THREE_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem512_poly_getnoise_eta1_4x" 192 false true
  MLKEM512_NOISE4_TAGS_SAFE MLKEM512_NOISE4_CBD_THREE);;

let MLKEM768_NOISE4_BODY_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem768_poly_getnoise_eta1_4x" 128 false false
  MLKEM768_NOISE4_TAGS_SAFE MLKEM768_NOISE4_CBD);;

let MLKEM768_NOISE4_BODY_THREE_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem768_poly_getnoise_eta1_4x" 128 false true
  MLKEM768_NOISE4_TAGS_SAFE MLKEM768_NOISE4_CBD_THREE);;

let MLKEM1024_NOISE4_BODY_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem1024_poly_getnoise_eta1_4x" 128 false false
  MLKEM1024_NOISE4_TAGS_SAFE MLKEM1024_NOISE4_CBD);;

let MLKEM1024_NOISE4_BODY_THREE_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem1024_poly_getnoise_eta1_4x" 128 false true
  MLKEM1024_NOISE4_TAGS_SAFE MLKEM1024_NOISE4_CBD_THREE);;

let MLKEM512_NOISE1122_BODY_SAFE = assuming_proofs (fun () -> RV32_NOISE_BODY_RULE ~safe:true "mlkem512_poly_getnoise_eta1122_4x" 192 true false
  MLKEM512_NOISE1122_TAGS_SAFE MLKEM512_NOISE1122_CBD);;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
