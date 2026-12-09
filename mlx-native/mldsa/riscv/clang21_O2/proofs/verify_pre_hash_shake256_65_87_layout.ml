(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

(* The wrapper instructions have the same offsets at both levels. The
   encoded OID, verify_internal target and callee frame are level-specific. *)
type verify_shake256_layout = {
  level : int;
  entry : int;
  core_entry : int;
  core_frame : int;
  oid : int;
  oid_records : int;
  pkbytes : int;
  sigbytes : int;
  matrix_rows : int;
  matrix_cols : int;
  challenge_weight : int;
  challenge_bytes : int;
  verify_ok : term;
  verify_mu : term;
  fips_param : term;
};;

let verify_shake256_65 = {
  level = 65; entry = layout "mldsa65_verify_pre_hash_shake256";
  core_entry = layout "mldsa65_verify_internal"; core_frame = 0xb0c0;
  oid = layout "rodata_mld_get_hash_oid65_oid_map_shake256";
  oid_records = layout "rodata_mld_get_hash_oid65_oid_map"; pkbytes = 1952; sigbytes = 3309;
  matrix_rows = 6; matrix_cols = 5; challenge_weight = 49; challenge_bytes = 48;
  verify_ok = `mldsa_verify65_ok`; verify_mu = `mldsa_verify65_mu`;
  fips_param = `mldsa65`;
};;

let verify_shake256_87 = {
  level = 87; entry = layout "mldsa87_verify_pre_hash_shake256";
  core_entry = layout "mldsa87_verify_internal"; core_frame = 0x121c0;
  oid = layout "rodata_mld_get_hash_oid87_oid_map_shake256";
  oid_records = layout "rodata_mld_get_hash_oid87_oid_map"; pkbytes = 2592; sigbytes = 4627;
  matrix_rows = 8; matrix_cols = 7; challenge_weight = 60; challenge_bytes = 64;
  verify_ok = `mldsa_verify87_ok`; verify_mu = `mldsa_verify87_mu`;
  fips_param = `mldsa87`;
};;

let verify_shake256_term cfg =
  let addresses = [
    "entry",0; "digest_jump",0x48; "digest_return",0x4c;
    "core_return",0xd8; "cleanup",0xdc; "prefix_wipe_jump",0xf0;
    "prefix_wipe_return",0xf4; "digest_wipe_jump",0x108;
    "digest_wipe_return",0x10c; "ret",0x130] in
  let numbers = map (fun (name,offset) -> name,cfg.entry+offset) addresses @ [
    "core_entry",cfg.core_entry; "core_frame",cfg.core_frame;
    "oid",cfg.oid; "pkbytes",cfg.pkbytes; "sigbytes",cfg.sigbytes;
    "frame",cfg.core_frame+464;
    "matrix_rows",cfg.matrix_rows; "matrix_cols",cfg.matrix_cols;
    "challenge_weight",cfg.challenge_weight; "challenge_bytes",cfg.challenge_bytes] in
  let substs = map (fun (name,n) ->
    mk_small_numeral n,mk_var("vh_" ^ name,`:num`)) numbers @
    map (fun (name,t) -> t,mk_var("vh_" ^ name,type_of t))
      ["ok",cfg.verify_ok; "mu",cfg.verify_mu; "fips_param",cfg.fips_param] in
  vsubst substs;;

let rv32_verify_shake256_wide_spills = new_definition
 `rv32_verify_shake256_wide_spills (s:riscvstate) sp ra r0 r1 r2 r3 r4 <=>
    read (memory :> bytes32(word_sub sp (word 4))) s = ra /\
    read (memory :> bytes32(word_sub sp (word 8))) s = r0 /\
    read (memory :> bytes32(word_sub sp (word 12))) s = r1 /\
    read (memory :> bytes32(word_sub sp (word 16))) s = r2 /\
    read (memory :> bytes32(word_sub sp (word 20))) s = r3 /\
    read (memory :> bytes32(word_sub sp (word 24))) s = r4`;;
