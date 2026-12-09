(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_44.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_random_common_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_common_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_prehash_shake256_common_spec.ml";;

let MLDSA_SIGN44_NATIVE_PURE_MU_STMT =
 mldsa_sign44_native_model (concl MLDSA_SIGNING_PURE_MU);;

let MLDSA_SIGN44_NATIVE_PURE_MU = assume_spec MLDSA_SIGN44_NATIVE_PURE_MU_STMT;;

let MLDSA_SIGN44_NATIVE_PH_RESULT_STMT =
 mldsa_sign44_native_model (concl MLDSA_SIGN_PH_RESULT);;

let MLDSA_SIGN44_NATIVE_PH_RESULT = assume_spec MLDSA_SIGN44_NATIVE_PH_RESULT_STMT;;

let MLDSA_SIGN44_NATIVE_XOF_RESULT_STMT =
 mldsa_sign44_native_model (concl MLDSA_SIGN_XOF_RESULT);;

let MLDSA_SIGN44_NATIVE_XOF_RESULT = assume_spec MLDSA_SIGN44_NATIVE_XOF_RESULT_STMT;;
