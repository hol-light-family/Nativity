(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_mask_seed_44_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_MASK_SEED_AND_MATRIX_CALL  =
  mldsa_signing_mask_seed "signature_44_mask_seed" 0xa0ac
    (layout "mldsa44_polyvec_matrix_expand_eager") 0x3020 0x7020 `S3`
    ~after:((`S4`,`\sp (coins:int32). word_add sp (word 0x70e0):int32`),
            (`S8`,`\sp (coins:int32). word_add sp (word 0xac3c):int32`)) ~clobbers:[`S2`;`S4`;`S8`]
    [0xa0d4;0xa0f0;0xa10c;0xa128;0xa13c;0xa164;0xa178;0xa194;0xa1b4];;
