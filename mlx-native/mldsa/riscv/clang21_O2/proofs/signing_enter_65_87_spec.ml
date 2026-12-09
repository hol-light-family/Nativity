(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_enter_44_spec.ml";;

let MLDSA_SIGN65_ENTER_EXEC = MLDSA_SIGNING_EXEC "signature_65_unpack_call"
  (layout "mldsa65_signature_internal",0xe864);;

let MLDSA_SIGN87_ENTER_EXEC = MLDSA_SIGNING_EXEC "signature_87_unpack_call"
  (layout "mldsa87_signature_internal",0x131ac);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_UNPACK_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_call MLDSA_SIGN65_ENTER_EXEC (layout "mldsa65_signature_internal")
    (layout "mldsa65_unpack_sk") 0x100b0 0xbc20 6 `S3`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_UNPACK_CALL  = assuming_proofs (fun () ->
  mldsa_signing_unpack_call MLDSA_SIGN87_ENTER_EXEC (layout "mldsa87_signature_internal")
    (layout "mldsa87_unpack_sk") 0x199b0 0x13c20 8 `S2`);;
