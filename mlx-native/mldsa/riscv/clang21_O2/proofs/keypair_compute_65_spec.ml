(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_compute_row_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_65_spec.ml";;

let MLDSA_NATIVE_COMPUTE_PACK_T0_T1_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_keypair_compute_pack 6 5 128 `mld_polyeta_unpack_4`
    (layout "mld_compute_pack_t0_t165") 0xe708 (layout "mldsa65_polyvec_matrix_expand_eager")
    MLDSA_NATIVE_POLYVEC_MATRIX_EXPAND_EAGER_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL
    MLDSA65_KEYPAIR_COMPUTE_ROWS MLDSA65_KEYPAIR_COMPUTE_CLEAR_AND_RETURN);;
