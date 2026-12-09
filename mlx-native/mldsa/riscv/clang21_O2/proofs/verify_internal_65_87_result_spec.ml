(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

let mldsa_verify_result_tac ok =
  REWRITE_TAC[ok;mld_verify_internal_ok;LET_DEF;LET_END_DEF;ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let MLDSA_VERIFY65_RESULT_STMT =
 `!sg key mu.
    let z = mld_polyvec_unpack 640 mld_polyz_unpack_19 (\j. sg(48+j)) in
    let hb = \j. sg(3248+j) in
    let rho = num_of_bytelist(list_of_seq key 32) in
    let c = num_of_bytelist(list_of_seq sg 48) in
    let rows = mld_polyvec_pack 128 mld_polyw1_pack_32
         (mld_polyvec (mld_verify_w1 5 mld_poly_use_hint_32 rho
             (mld_polyvec_map mld_poly_ntt z) (mld_poly_ntt (mld_poly_challenge 49 48 c)) key 55 hb)) in
    mldsa_verify65_ok sg key mu <=>
      mld_polyvec_chknorm 5 z (word 524092)=word 0 /\
      (!i. i<6 ==> mld_unpack_hints_ret 55 6 hb i=word 0) /\
      (!i. i<48 ==> sg i = mld_shake256_byte 832
                            (mu+2 EXP 512 * num_of_bytelist(list_of_seq rows 768)) i)`;;

let MLDSA_VERIFY65_RESULT = assume_spec MLDSA_VERIFY65_RESULT_STMT;;

let MLDSA_VERIFY87_RESULT_STMT =
 `!sg key mu.
    let z = mld_polyvec_unpack 640 mld_polyz_unpack_19 (\j. sg(64+j)) in
    let hb = \j. sg(4544+j) in
    let rho = num_of_bytelist(list_of_seq key 32) in
    let c = num_of_bytelist(list_of_seq sg 64) in
    let rows = mld_polyvec_pack 128 mld_polyw1_pack_32
         (mld_polyvec (mld_verify_w1 7 mld_poly_use_hint_32 rho
             (mld_polyvec_map mld_poly_ntt z) (mld_poly_ntt (mld_poly_challenge 60 64 c)) key 75 hb)) in
    mldsa_verify87_ok sg key mu <=>
      mld_polyvec_chknorm 7 z (word 524168)=word 0 /\
      (!i. i<8 ==> mld_unpack_hints_ret 75 8 hb i=word 0) /\
      (!i. i<64 ==> sg i = mld_shake256_byte 1088
                            (mu+2 EXP 512 * num_of_bytelist(list_of_seq rows 1024)) i)`;;

let MLDSA_VERIFY87_RESULT = assume_spec MLDSA_VERIFY87_RESULT_STMT;;
