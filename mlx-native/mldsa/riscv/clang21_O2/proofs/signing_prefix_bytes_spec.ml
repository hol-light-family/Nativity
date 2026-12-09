(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

let MLDSA_SIGNING_BYTES_COMBINE_STMT =
 `!a m n (s:riscvstate). read (memory :> bytes(a,m+n)) s =
      read (memory :> bytes(a,m)) s +
      2 EXP (8*m) * read (memory :> bytes(word_add a (word m),n)) s`;;

let MLDSA_SIGNING_BYTES_COMBINE = assume_spec MLDSA_SIGNING_BYTES_COMBINE_STMT;;

let MLDSA_SIGNING_BYTES2_STMT =
 `!a (s:riscvstate). read (memory :> bytes(a,2)) s =
     val(read (memory :> bytes8 a) s) +
     256 * val(read (memory :> bytes8 (word_add a (word 1))) s)`;;

let MLDSA_SIGNING_BYTES2 = assume_spec MLDSA_SIGNING_BYTES2_STMT;;

let MLDSA_SIGNING_BYTES_APPEND_STMT =
 `!a b. num_of_bytelist(APPEND a b) =
      num_of_bytelist a + 2 EXP (8 * LENGTH a) * num_of_bytelist b`;;

let MLDSA_SIGNING_BYTES_APPEND = assume_spec MLDSA_SIGNING_BYTES_APPEND_STMT;;

let MLDSA_SIGNING_PREFIX_PURE_STMT =
 `!s p cl pl l. LENGTH cl = l /\
     read (memory :> bytes8 p) s = word 0 /\
     read (memory :> bytes8 (word_add p (word 1))) s = word l /\
     read (memory :> bytes(word_add p (word 2),l)) s = num_of_bytelist cl
     ==> read (memory :> bytes(p,2+l)) s =
         num_of_bytelist(mld_domain_separation_prefix 0 cl pl)`;;

let MLDSA_SIGNING_PREFIX_PURE = assume_spec MLDSA_SIGNING_PREFIX_PURE_STMT;;

let MLDSA_SIGNING_PREFIX_HASH_STMT =
 `!s p h cl pl l n. ~(h = 0) /\ LENGTH cl = l /\ LENGTH pl = n /\
     read (memory :> bytes8 p) s = word 1 /\
     read (memory :> bytes8 (word_add p (word 1))) s = word l /\
     read (memory :> bytes(word_add p (word 2),l)) s = num_of_bytelist cl /\
     read (memory :> bytes(word_add (word_add p (word l)) (word 2),11)) s =
       num_of_bytelist(mld_prehash_oid h) /\
     read (memory :> bytes(word_add (word_add p (word l)) (word 13),n)) s = num_of_bytelist pl
     ==> read (memory :> bytes(p,2+l+11+n)) s =
         num_of_bytelist(mld_domain_separation_prefix h cl pl)`;;

let MLDSA_SIGNING_PREFIX_HASH = assume_spec MLDSA_SIGNING_PREFIX_HASH_STMT;;
