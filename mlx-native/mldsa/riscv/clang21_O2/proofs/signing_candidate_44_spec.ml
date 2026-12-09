(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_response_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_44_spec.ml";;

(* zpack reads four coefficients of row r per nine output bytes. *)
let MLDSA_SIGN44_PACK_Z_ROW_STMT =
 `!z r j. j<576 ==> mld_polyz_pack_17 (mld_poly_of (mld_polyvec z) r) j = mld_polyz_pack_17 (z r) j`;;

let MLDSA_SIGN44_PACK_Z_ROW = assume_spec MLDSA_SIGN44_PACK_Z_ROW_STMT;;

let MLDSA_SIGN44_RESPONSE_ENCODING_STMT =
 `!sig c z x B s. rv32_mldsa44_response_bytes sig (num_of_bytelist(list_of_seq c 32)) z x B s ==>
    read(memory :> bytes(sig,2420)) s = num_of_bytelist(list_of_seq
       (\t. if t<32 then c t else if t<2336 then mld_polyvec_pack 576 mld_polyz_pack_17 (mld_polyvec z) (t-32)
            else mld_pack_hints 80 4 (mld_polyvec_make_hint_88 x B) (t-2336)) 2420)`;;

let MLDSA_SIGN44_RESPONSE_ENCODING = assume_spec MLDSA_SIGN44_RESPONSE_ENCODING_STMT;;
