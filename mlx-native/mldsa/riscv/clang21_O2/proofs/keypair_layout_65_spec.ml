(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_large_layout.ml";;

let MLDSA65_KEYPAIR_ETA_TERMINATES,MLDSA65_KEYPAIR_SECRET_LAYOUT,
    MLDSA65_KEYPAIR_ENCODED_PK,MLDSA65_KEYPAIR_ENCODED_SK  = assuming_proofs (fun () ->
  mldsa_large_keypair_layout 6 5 4 128 `mld_polyeta_pack_4` `mld_polyeta_unpack_4` MLD_KEYPAIR_S_PACK_4
    mld_keypair_terminates_65 mld_keypair_declass_65 mld_keypair_pk_65 mld_keypair_sk_65);;
