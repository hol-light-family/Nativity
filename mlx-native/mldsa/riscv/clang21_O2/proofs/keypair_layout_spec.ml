(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_layout_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_keypair.ml";;

needs "mldsa/lib/mldsa_native_sampling.ml";;

needs "mldsa/lib/mldsa_native_fips204_pack.ml";;

let MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8_STMT =
 `!a n (f:num->byte) s:riscvstate.
     read(memory :> bytes(a,n)) s = num_of_bytelist(list_of_seq f n) <=>
     !j. j<n ==> read(memory :> bytes8(word_add a (word j))) s = f j`;;

let MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8 = assume_spec MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8_STMT;;

(* ------------------------------------------------------------------------- *)
(* The seed buffer: the 128 bytes of SHAKE256 of seed || k || l, with rho in *)
(* the first 32 and rho' in the next 64.                                     *)
(* ------------------------------------------------------------------------- *)

let MLDSA_RV32_KEYPAIR_SEEDBUF_STMT =
 `!(a:int32) k l seed s.
        read(memory :> bytes(a,128)) s =
        num_of_bytelist
         (list_of_seq (mld_shake256_byte 34 (seed + 2 EXP 256 * (k + 256 * l)))
                      128)
        ==> (!j. j < 128
                 ==> read(memory :> bytes8(word_add a (word j))) s =
                     mld_keypair_seedbuf k l seed j) /\
            read(memory :> bytes(a,32)) s = mld_keypair_rho k l seed /\
            read(memory :> bytes(word_add a (word 32),64)) s =
            mld_keypair_rhoprime k l seed`;;

let MLDSA_RV32_KEYPAIR_SEEDBUF = assume_spec MLDSA_RV32_KEYPAIR_SEEDBUF_STMT;;

(* ------------------------------------------------------------------------- *)
(* A vector in memory from its polynomials: k polynomials of 256 32-bit      *)
(* coefficients, or of p bytes, from offset off, as the callees give them.   *)
(* ------------------------------------------------------------------------- *)

let MLDSA_RV32_KEYPAIR_JOIN32_STMT =
 `!(a:int32) off (f:num->int32) k s.
        (!i. i < k
             ==> !l. l < 256
                     ==> read(memory :> bytes32
                               (word_add a (word((off + 1024 * i) + 4 * l))))
                           s =
                         f(256 * i + l))
        ==> !j. j < 256 * k
                ==> read(memory :> bytes32(word_add a (word(off + 4 * j)))) s =
                    f j`;;

let MLDSA_RV32_KEYPAIR_JOIN32 = assume_spec MLDSA_RV32_KEYPAIR_JOIN32_STMT;;

let MLDSA_RV32_KEYPAIR_JOIN8_STMT =
 `!(a:int32) off p (f:num->byte) k s.
        (!i. i < k
             ==> !l. l < p
                     ==> read(memory :> bytes8
                               (word_add a (word((off + p * i) + l)))) s =
                         f(p * i + l))
        ==> !j. j < p * k
                ==> read(memory :> bytes8(word_add a (word(off + j)))) s =
                    f j`;;

let MLDSA_RV32_KEYPAIR_JOIN8 = assume_spec MLDSA_RV32_KEYPAIR_JOIN8_STMT;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the public key from rho and the packed t1, and those of the  *)
(* secret key from rho, the key, tr, the packed s and the packed t0.         *)
(* ------------------------------------------------------------------------- *)

let MLDSA_RV32_KEYPAIR_PK_BYTES_STMT =
 `!(a:int32) s eta k l (pack:(num->int32)->num->byte)
    (unpack:(num->byte)->num->int32) p seed.
        read(memory :> bytes(a,32)) s = mld_keypair_rho k l seed /\
        (!j. j < 320 * k
             ==> read(memory :> bytes8(word_add a (word(32 + j)))) s =
                 mld_polyvec_pack 320 mld_polyt1_pack
                  (mld_polyvec_map mld_poly_power2round_hi
                    (mld_keypair_t eta k l pack unpack p seed)) j)
        ==> !j. j < 32 + 320 * k
                ==> read(memory :> bytes8(word_add a (word j))) s =
                    mld_keypair_pk eta k l pack unpack p seed j`;;

let MLDSA_RV32_KEYPAIR_PK_BYTES = assume_spec MLDSA_RV32_KEYPAIR_PK_BYTES_STMT;;

let MLDSA_RV32_KEYPAIR_SK_BYTES_STMT =
 `!(a:int32) s eta k l (pack:(num->int32)->num->byte)
    (unpack:(num->byte)->num->int32) p seed.
        (!j. j < 32
             ==> read(memory :> bytes8(word_add a (word j))) s =
                 mld_keypair_seedbuf k l seed j) /\
        (!j. j < 32
             ==> read(memory :> bytes8(word_add a (word(32 + j)))) s =
                 mld_keypair_seedbuf k l seed (96 + j)) /\
        (!j. j < 64
             ==> read(memory :> bytes8(word_add a (word(64 + j)))) s =
                 mld_shake256_byte (32 + 320 * k)
                  (num_of_bytelist
                    (list_of_seq (mld_keypair_pk eta k l pack unpack p seed)
                                 (32 + 320 * k))) j) /\
        (!j. j < (l + k) * p
             ==> read(memory :> bytes8(word_add a (word(128 + j)))) s =
                 mld_polyvec_pack p pack (mld_keypair_s eta k l seed) j) /\
        (!j. j < 416 * k
             ==> read(memory :> bytes8
                       (word_add a (word((128 + (l + k) * p) + j)))) s =
                 mld_polyvec_pack 416 mld_polyt0_pack
                  (mld_polyvec_map mld_poly_power2round_lo
                    (mld_keypair_t eta k l pack unpack p seed)) j)
        ==> !j. j < (128 + (l + k) * p) + 416 * k
                ==> read(memory :> bytes8(word_add a (word j))) s =
                    mld_keypair_sk eta k l pack unpack p seed j`;;

let MLDSA_RV32_KEYPAIR_SK_BYTES = assume_spec MLDSA_RV32_KEYPAIR_SK_BYTES_STMT;;
