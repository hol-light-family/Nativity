(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_seed_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_mask_seed "signature_65_mask_seed" 0xe8a8
    (layout "mldsa65_polyvec_matrix_expand_eager") 0x4420 0xbc20 `S3`
    ~after:((`S3`,`\sp (coins:int32). word_add sp (word 0xbca0):int32`),
            (`S4`,`\(sp:int32) (coins:int32). coins`)) ~clobbers:[`S2`]
    [0xe8c4;0xe8e0;0xe8fc;0xe918;0xe92c;0xe950;0xe964;0xe980;0xe9a0]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL  = assuming_proofs (fun () ->
  mldsa_signing_mask_seed "signature_87_mask_seed" 0x131e4
    (layout "mldsa87_polyvec_matrix_expand_eager") 0x5c20 0x13c20 `S2`
    ~after:((`S10`,`\sp (coins:int32). word_add sp (word 0x13ca0):int32`),
            (`S4`,`\(sp:int32) (coins:int32). coins`)) ~clobbers:[`S2`;`S10`]
    [0x13204;0x13220;0x1323c;0x13258;0x1326c;0x13290;0x132a4;0x132c0;0x132e0]);;
