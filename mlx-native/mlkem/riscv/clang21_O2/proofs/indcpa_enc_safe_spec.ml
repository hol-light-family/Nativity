(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/gen_matrix_spec.ml";;

let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT ["m";"r"] (fun post -> [hd post;el 1 post;last post]);;
let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT ["m";"r"] (fun post -> [hd post;el 1 post;last post]);;

let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT ["m";"r"] (fun post -> [hd post;el 1 post;last post]);;
let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

(* K3 uses three PLT copies to prepare the last scalar matrix sample.
   Keep the ordinary safety-only interface as a separate obligation. *)
let rv32_indcpa_enc_seed_sites_stmt stmt =
  let vs,b=strip_forall stmt in
  list_mk_forall(vs,mk_imp(mk_conj(lhand b,rv32_matrix_seed_copies),rand b));;

let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_STMT =
  rv32_indcpa_enc_seed_sites_stmt MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES =
  assume_spec MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES_STMT;;
