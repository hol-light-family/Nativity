(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

(* The shared mathematical proof binds these names as variables. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_verify.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

let MLDSA_VERIFY65_MU_FIPS204_STMT =
 `!sg key mu. mu < 2 EXP 512 ==>
    (word_zx (mld_verify_status
      (mldsa_verify_mu mldsa65 (list_of_seq key 1952) (bytelist_of_num 64 mu)
        (list_of_seq sg 3309))):int32) =
      if mldsa_verify65_ok sg key mu then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY65_MU_FIPS204 = assume_spec MLDSA_VERIFY65_MU_FIPS204_STMT;;

let MLDSA_VERIFY65_HASH_FIPS204_STMT =
 `!sg key p m.
    (word_zx (mld_verify_status
      (mldsa_verify_internal mldsa65 (list_of_seq key 1952) (APPEND p m)
        (list_of_seq sg 3309))):int32) =
      if mldsa_verify65_ok sg key (mldsa_verify65_mu (word 0) key p m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY65_HASH_FIPS204 = assume_spec MLDSA_VERIFY65_HASH_FIPS204_STMT;;

let MLDSA_VERIFY65_INTERNAL_FIPS204_STMT =
 `!sg key ext p m mu. ext=word 0 \/ mu<2 EXP 512 ==>
    (word_zx (mld_verify_status
      (if ext=word 0 then
         mldsa_verify_internal mldsa65 (list_of_seq key 1952) (APPEND p m)
           (list_of_seq sg 3309)
       else mldsa_verify_mu mldsa65 (list_of_seq key 1952) (bytelist_of_num 64 mu)
           (list_of_seq sg 3309))):int32) =
      if mldsa_verify65_ok sg key (mldsa_verify65_mu ext key p m mu)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY65_INTERNAL_FIPS204 = assume_spec MLDSA_VERIFY65_INTERNAL_FIPS204_STMT;;

let MLDSA_VERIFY87_MU_FIPS204_STMT =
 `!sg key mu. mu < 2 EXP 512 ==>
    (word_zx (mld_verify_status
      (mldsa_verify_mu mldsa87 (list_of_seq key 2592) (bytelist_of_num 64 mu)
        (list_of_seq sg 4627))):int32) =
      if mldsa_verify87_ok sg key mu then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY87_MU_FIPS204 = assume_spec MLDSA_VERIFY87_MU_FIPS204_STMT;;

let MLDSA_VERIFY87_HASH_FIPS204_STMT =
 `!sg key p m.
    (word_zx (mld_verify_status
      (mldsa_verify_internal mldsa87 (list_of_seq key 2592) (APPEND p m)
        (list_of_seq sg 4627))):int32) =
      if mldsa_verify87_ok sg key (mldsa_verify87_mu (word 0) key p m 0)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY87_HASH_FIPS204 = assume_spec MLDSA_VERIFY87_HASH_FIPS204_STMT;;

let MLDSA_VERIFY87_INTERNAL_FIPS204_STMT =
 `!sg key ext p m mu. ext=word 0 \/ mu<2 EXP 512 ==>
    (word_zx (mld_verify_status
      (if ext=word 0 then
         mldsa_verify_internal mldsa87 (list_of_seq key 2592) (APPEND p m)
           (list_of_seq sg 4627)
       else mldsa_verify_mu mldsa87 (list_of_seq key 2592) (bytelist_of_num 64 mu)
           (list_of_seq sg 4627))):int32) =
      if mldsa_verify87_ok sg key (mldsa_verify87_mu ext key p m mu)
      then word 0 else word 0xfffffffa`;;

let MLDSA_VERIFY87_INTERNAL_FIPS204 = assume_spec MLDSA_VERIFY87_INTERNAL_FIPS204_STMT;;
