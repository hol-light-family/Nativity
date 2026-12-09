(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_attempt_clear_65_87_spec.ml";;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CLEAR_ATTEMPT  =
  mldsa_signing_larger_clear_attempt "signature_65_clear_attempt" 0xee24 0xbd20 ~lanes:(5,6)
    ~index:`S3` ~status:`S7` ~lanereg:`S11` ~mureg:`S6` ~bufreg:`S9` ~lenreg:`S8`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CLEAR_ATTEMPT  =
  mldsa_signing_larger_clear_attempt "signature_87_clear_attempt" 0x13748 0x13d20 ~lanes:(7,8)
    ~index:`S11` ~status:`S6` ~lanereg:`S3` ~mureg:`S10` ~bufreg:`S8` ~lenreg:`S7`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CLEAR_WITH_MU  =
  mldsa_signing_larger_clear_attempt ~after_reset:true "signature_65_clear_with_mu" 0xee24 0xbd20 ~lanes:(5,6)
    ~index:`S3` ~status:`S7` ~lanereg:`S11` ~mureg:`S6` ~bufreg:`S9` ~lenreg:`S8`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CLEAR_WITH_MU  =
  mldsa_signing_larger_clear_attempt ~after_reset:true "signature_87_clear_with_mu" 0x13748 0x13d20 ~lanes:(7,8)
    ~index:`S11` ~status:`S6` ~lanereg:`S3` ~mureg:`S10` ~bufreg:`S8` ~lenreg:`S7`;;
