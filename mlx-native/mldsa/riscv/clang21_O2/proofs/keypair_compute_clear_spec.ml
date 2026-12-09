(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_clear_spec.ml";;

(* Wipe the two polynomial temporaries and the complete expanded matrix
   before restoring the saved registers and returning to keypair_internal. *)
let MLDSA44_KEYPAIR_COMPUTE_CLEAR_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_clear_frame 44 false 16 0x9e9c [0x9eac;0x9ec0;0x9ed8] 0x9f08);;

let MLDSA65_KEYPAIR_COMPUTE_CLEAR_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_clear_frame 65 false 30 0xe688 [0xe69c;0xe6b4;0xe6d8] 0xe704);;

let MLDSA87_KEYPAIR_COMPUTE_CLEAR_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_rv32_keypair_clear_frame 87 false 56 0x12fd4 [0x12fe8;0x13000;0x13020] 0x1304c);;
