(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_65_spec.ml";;

let mldsa65_keypair_pack_group entry first bufs live =
  mldsa_keypair_pack_s_group entry (layout "mldsa65_polyeta_pack") first bufs live
    `mld_polyeta_pack_4` 128 16
    MLDSA_NATIVE_POLYETA_PACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL;;

let MLDSA65_KEYPAIR_PACK_ETA_GROUP_1  = assuming_proofs (fun () ->
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  mldsa65_keypair_pack_group 0xe2f0 1024 [32;1056;2080;3104] [`S6`,local 1056;`S5`,local 2080;`S4`,local 3104]);;

let MLDSA65_KEYPAIR_PACK_ETA_GROUP_2  = assuming_proofs (fun () ->
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let key n=vsubst[mk_small_numeral n,`n:num`] `word_add sk (word n):int32` in
  mldsa65_keypair_pack_group 0xe36c 640 [4128;32;1056] [`S9`,local 4128;`S3`,key 768;`S6`,local 1056]);;

let MLDSA65_KEYPAIR_PACK_ETA_GROUP_3  = assuming_proofs (fun () ->
  let local n=vsubst[mk_small_numeral n,`n:num`] `word_add sp (word n):int32` in
  let key n=vsubst[mk_small_numeral n,`n:num`] `word_add sk (word n):int32` in
  mldsa65_keypair_pack_group 0xe3cc 128 [32;1056;2080;3104] [`S7`,key 128;`S6`,local 1056;`S5`,local 2080;`S4`,local 3104]);;
