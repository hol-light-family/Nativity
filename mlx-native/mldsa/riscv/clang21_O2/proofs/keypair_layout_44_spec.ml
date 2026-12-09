(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

let MLDSA44_KEYPAIR_ETA_TERMINATES_STMT =
 `!seed j. mld_keypair_terminates_44 seed /\ j<8 ==>
     mld_rej_eta_terminates 2 (mld_shake256_stream 66 (mld_keypair_rhoprime 4 4 seed+2 EXP 512*val(word j:byte))) /\
     mld_poly_uniform_eta_declass 2 (mld_shake256_stream 66 (mld_keypair_rhoprime 4 4 seed+2 EXP 512*val(word j:byte)))=
       mld_keypair_declass_44 seed j`;;

let MLDSA44_KEYPAIR_ETA_TERMINATES = assume_spec MLDSA44_KEYPAIR_ETA_TERMINATES_STMT;;

let MLDSA44_KEYPAIR_SECRET_LAYOUT_STMT =
 `!sp sk seed s:riscvstate.
    (!r. r<4 ==> read(memory :> bytes(word_add sp (word(32+1024*r)),1024)) s =
         num_of_wordlist(list_of_seq(mld_poly_uniform_eta 2 (mld_keypair_rhoprime 4 4 seed) (word r)) 256)) /\
    (!r. r<8 ==> !j. j<96 ==> read(memory :> bytes8(word_add sk (word((128+96*r)+j)))) s =
         mld_polyeta_pack_2 (mld_poly_uniform_eta 2 (mld_keypair_rhoprime 4 4 seed) (word r)) j) ==>
    (!i. i<1024 ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s = mld_keypair_s 2 4 4 seed i) /\
    (!i. i<768 ==> read(memory :> bytes8(word_add sk (word(128+i)))) s =
         mld_polyvec_pack 96 mld_polyeta_pack_2 (mld_keypair_s 2 4 4 seed) i) /\
    (!r. r<4 ==> !j. j<96 ==> read(memory :> bytes8(word_add sk (word((512+96*r)+j)))) s =
         mld_polyvec_pack 96 mld_polyeta_pack_2 (mld_keypair_s 2 4 4 seed) (384+96*r+j))`;;

let MLDSA44_KEYPAIR_SECRET_LAYOUT = assume_spec MLDSA44_KEYPAIR_SECRET_LAYOUT_STMT;;

let MLDSA44_KEYPAIR_ENCODED_PK_STMT =
 `!pk seed s:riscvstate.
    read(memory :> bytes(pk,32)) s = mld_keypair_rho 4 4 seed /\
    (!r. r<4 ==> !j. j<320 ==> read(memory :> bytes8(word_add pk (word((32+320*r)+j)))) s =
       mld_polyvec_pack 320 mld_polyt1_pack (mld_polyvec_map mld_poly_power2round_hi
         (mld_keypair_t 2 4 4 mld_polyeta_pack_2 mld_polyeta_unpack_2 96 seed)) (320*r+j)) ==>
    read(memory :> bytes(pk,1312)) s = num_of_bytelist(list_of_seq(mld_keypair_pk_44 seed) 1312)`;;

let MLDSA44_KEYPAIR_ENCODED_PK = assume_spec MLDSA44_KEYPAIR_ENCODED_PK_STMT;;

let MLDSA44_KEYPAIR_ENCODED_SK_STMT =
 `!sk seed s:riscvstate.
    read(memory :> bytes(sk,32)) s=mld_keypair_rho 4 4 seed /\
    read(memory :> bytes(word_add sk (word 32),32)) s=num_of_bytelist(list_of_seq (\j. mld_keypair_seedbuf 4 4 seed (96+j)) 32) /\
    read(memory :> bytes(word_add sk (word 64),64)) s=num_of_bytelist(list_of_seq
      (mld_shake256_byte 1312 (num_of_bytelist(list_of_seq (mld_keypair_pk_44 seed) 1312))) 64) /\
    (!j. j<768 ==> read(memory :> bytes8(word_add sk (word(128+j)))) s=
        mld_polyvec_pack 96 mld_polyeta_pack_2 (mld_keypair_s 2 4 4 seed) j) /\
    (!r. r<4 ==> !j. j<416 ==> read(memory :> bytes8(word_add sk (word((896+416*r)+j)))) s =
       mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo
         (mld_keypair_t 2 4 4 mld_polyeta_pack_2 mld_polyeta_unpack_2 96 seed)) (416*r+j)) ==>
    read(memory :> bytes(sk,2560)) s = num_of_bytelist(list_of_seq(mld_keypair_sk_44 seed) 2560)`;;

let MLDSA44_KEYPAIR_ENCODED_SK = assume_spec MLDSA44_KEYPAIR_ENCODED_SK_STMT;;
