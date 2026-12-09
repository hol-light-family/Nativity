(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s_87_spec.ml";;

let MLDSA87_KEYPAIR_PACK_ETA_GROUP_1  =
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  mldsa87_keypair_pack_group 0x12bb0 1184 [32;1056;2080;3104] [`S6`,local 1056;`S5`,local 2080;`S4`,local 3104];;

let MLDSA87_KEYPAIR_PACK_ETA_GROUP_2  =
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let key n=vsubst[mk_small_numeral n,`n:num`] `word_add sk (word n):int32` in
  mldsa87_keypair_pack_group 0x12c20 800 [32;1056;2080;3104] [`S3`,key 800;`S6`,local 1056;`S5`,local 2080;`S4`,local 3104];;

let MLDSA87_KEYPAIR_PACK_ETA_GROUP_3  =
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  mldsa87_keypair_pack_group 0x12cb0 512 [4128;5152;6176] [`S9`,local 4128;`S10`,local 5152;`S11`,local 6176];;

let MLDSA87_KEYPAIR_PACK_ETA_GROUP_4  =
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let key n=vsubst[mk_small_numeral n,`n:num`] `word_add sk (word n):int32` in
  mldsa87_keypair_pack_group 0x12d0c 128 [32;1056;2080;3104] [`memory :> bytes32(word_add sp (word 24))`,key 128;`S6`,local 1056;`S5`,local 2080;`S4`,local 3104];;
