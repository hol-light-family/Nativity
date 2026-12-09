(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_exit_44_spec.ml";;

(* Failed attempts at the limit clear the whole caller signature. Both
   exits then clear t0, s2, s1, the eager matrix, and the 256-byte
   buffer holding seeds and hashes before restoring the ABI registers. *)
let mldsa_signing_larger_exit name entry finish sigbytes status l k calls =
  let clear=mldsa_signing_clear_stmt entry status l k in
  let sizes=[1024*k;1024*k;1024*l;1024*l*k;256] in
  let total=itlist (+) sizes 0 in
  let _,wipes=List.fold_left2 (fun (off,acc) pc n -> off+n,(pc,off,n)::acc) (32,[]) calls sizes in
  let stmt=mldsa_signing_exit_stmt clear entry sigbytes total in
  let exec=MLDSA_SIGNING_EXEC name (entry-24,finish+4) in
  mldsa_signing_exit stmt exec entry sigbytes (rev wipes) finish;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_EXIT_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_signing_larger_exit "signature_65_exit" 0xef8c 0xf094 3309 `S7` 5 6
    [0xefa8;0xefd0;0xeffc;0xf028;0xf050]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_EXIT_AND_RETURN  = assuming_proofs (fun () ->
  mldsa_signing_larger_exit "signature_87_exit" 0x138b0 0x139ac 4627 `S6` 7 8
    [0x138c4;0x138ec;0x13918;0x13940;0x13968]);;
