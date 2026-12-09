(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_large_layout.ml";;

let MLDSA87_KEYPAIR_ETA_TERMINATES,MLDSA87_KEYPAIR_SECRET_LAYOUT,
    MLDSA87_KEYPAIR_ENCODED_PK,MLDSA87_KEYPAIR_ENCODED_SK  = assuming_proofs (fun () ->
  mldsa_large_keypair_layout 8 7 2 96 `mld_polyeta_pack_2` `mld_polyeta_unpack_2` MLD_KEYPAIR_S_PACK_2
    mld_keypair_terminates_87 mld_keypair_declass_87 mld_keypair_pk_87 mld_keypair_sk_87);;
