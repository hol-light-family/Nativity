(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_PK_FROM_SK_VAL256_STMT =
 `!a s:riscvstate. val(read(memory :> bytes256 a) s)=read(memory :> bytes(a,32)) s`;;

let MLDSA_PK_FROM_SK_VAL256 = assume_spec MLDSA_PK_FROM_SK_VAL256_STMT;;

let MLDSA_PK_FROM_SK_HEADER_BYTES_STMT =
 `!sk siz skb s:riscvstate. 128<=siz /\
    (!j. j<siz ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) ==>
    read(memory :> bytes256 sk) s=word(mld_sk_rho skb) /\
    read(memory :> bytes(word_add sk (word 64),64)) s=num_of_bytelist(list_of_seq (\j. skb(64+j)) 64)`;;

let MLDSA_PK_FROM_SK_HEADER_BYTES = assume_spec MLDSA_PK_FROM_SK_HEADER_BYTES_STMT;;

let MLDSA_PK_FROM_SK_SLICE_STMT =
 `!sk siz skb s:riscvstate. (!j. j<siz ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) ==>
   !off len. off+len<=siz ==> !i. i<len ==> read(memory :> bytes8(word_add sk (word(off+i)))) s=skb(off+i)`;;

let MLDSA_PK_FROM_SK_SLICE = assume_spec MLDSA_PK_FROM_SK_SLICE_STMT;;

let MLDSA_PK_FROM_SK_S2_ROWS_STMT =
 `!sk siz skb s:riscvstate. (!j. j<siz ==> read(memory :> bytes8(word_add sk (word j))) s=skb j) ==>
   !off p k. off+p*k<=siz ==> !r. r<k ==> !i. i<p ==>
    read(memory :> bytes8(word_add sk (word(off+(p*r+i))))) s=skb(off+(p*r+i))`;;

let MLDSA_PK_FROM_SK_S2_ROWS = assume_spec MLDSA_PK_FROM_SK_S2_ROWS_STMT;;

let MLDSA_PK_FROM_SK_ENCODED_PK_STMT =
 `!pk s k l unpack p skb.
    read(memory :> bytes(pk,32)) s=mld_sk_rho skb /\
    (!r. r<k ==> !j. j<320 ==>
      read(memory :> bytes8(word_add pk (word(32+(320*r+j))))) s=
        mld_polyvec_pack 320 mld_polyt1_pack
         (mld_polyvec_map mld_poly_power2round_hi (mld_pk_from_sk_t l unpack p skb)) (320*r+j)) ==>
    read(memory :> bytes(pk,32+320*k)) s=num_of_bytelist(list_of_seq (mld_pk_from_sk_pk l unpack p skb) (32+320*k))`;;

let MLDSA_PK_FROM_SK_ENCODED_PK = assume_spec MLDSA_PK_FROM_SK_ENCODED_PK_STMT;;
