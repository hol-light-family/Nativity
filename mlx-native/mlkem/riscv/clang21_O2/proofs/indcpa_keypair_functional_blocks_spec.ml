(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_hash_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_pack_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_wipes_spec.ml";;

let MLKEM512_INDCPA_KEYPAIR_HASH_CORRECT = assuming_proofs (fun () ->
  RV32_INDCPA_HASH_RULE ~functional:true 2 MLKEM512_INDCPA_KEYPAIR_SHA3_512_CALL);;
let RV32_INDCPA_KEYPAIR_PACK_K2_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RULE ~functional:true 2
  MLKEM_NATIVE_POLYVEC_TOBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT);;
let RV32_INDCPA_KEYPAIR_WIPES_K2_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE ~functional:true 2);;

let MLKEM768_INDCPA_KEYPAIR_HASH_CORRECT = assuming_proofs (fun () ->
  RV32_INDCPA_HASH_RULE ~functional:true 3 MLKEM768_INDCPA_KEYPAIR_SHA3_512_CALL);;
let RV32_INDCPA_KEYPAIR_PACK_K3_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RULE ~functional:true 3
  MLKEM_NATIVE_POLYVEC_TOBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT);;
let RV32_INDCPA_KEYPAIR_WIPES_K3_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE ~functional:true 3);;

let MLKEM1024_INDCPA_KEYPAIR_HASH_CORRECT = assuming_proofs (fun () ->
  RV32_INDCPA_HASH_RULE ~functional:true 4 MLKEM1024_INDCPA_KEYPAIR_SHA3_512_CALL);;
let RV32_INDCPA_KEYPAIR_PACK_K4_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RULE ~functional:true 4
  MLKEM_NATIVE_POLYVEC_TOBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT);;
let RV32_INDCPA_KEYPAIR_WIPES_K4_CORRECT = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_WIPES_RULE ~functional:true 4);;
