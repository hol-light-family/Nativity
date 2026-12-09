(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The image of mldsa-native's libmldsa.so for RV32IM, compiled by clang 21  *)
(* with -O2 (see mldsa/riscv/README.md): the names of its addresses and      *)
(* sizes (layout.ml) and its contents (image.ml). The image is              *)
(*                                                                           *)
(*   rv32im_mldsa_multilevel_O2_image pc mc mf mr                            *)
(*                                                                           *)
(* the list of the four PT_LOAD segments of the file at the load address pc, *)
(* each as its address and bytes, with the dynamic relocations applied: the  *)
(* pointer tables of prepare_domain_separation_prefix hold pc plus the       *)
(* offsets of their targets, and the GOT entries got_memcpy, got_memset and  *)
(* got_randombytes hold the addresses mc, mf and mr of the C library         *)
(* functions. Unlike the AArch64 images, the bytes thus depend on pc, so the *)
(* theorems state that the image is loaded at pc with                        *)
(*                                                                           *)
(*   ALL (\(a,bs). bytes_loaded s a bs)                                      *)
(*       (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr))    *)
(*                                                                           *)
(* rather than with aligned_bytes_loaded of one constant. They assume that   *)
(* pc is a multiple of 4096, as the dynamic loader places the file, and that *)
(* the image does not wrap around the end of the address space, i.e.         *)
(* pc + libmldsa_size <= 2 EXP 32. A function f of the image is at pc + f.   *)
(* ========================================================================= *)

needs "riscv/proofs/base.ml";;
needs "mldsa/riscv/clang21_O2/layout.ml";;
needs "mldsa/riscv/clang21_O2/image.ml";;

(* ------------------------------------------------------------------------- *)
(* The jump tables of the switch on the hash function in                     *)
(* mldsaNN_prepare_domain_separation_prefix, 13 offsets of 4 bytes for the   *)
(* hash IDs 0 to 12 in .rodata, which have no symbol in the file.            *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_objects [
  "mldsa44_prepare_domain_separation_prefix_jump_table", 0x11d8, 52;
  "mldsa65_prepare_domain_separation_prefix_jump_table", 0x12cc, 52;
  "mldsa87_prepare_domain_separation_prefix_jump_table", 0x13c0, 52]);;

(* ------------------------------------------------------------------------- *)
(* The 11 DER bytes of the OID of SHAKE256 (hash ID 12) in the OID table     *)
(* rodata_mld_get_hash_oidNN_oid_map: the last of its 12 records of 16       *)
(* bytes, after the 4-byte type field. The SHAKE256 pre-hash functions read  *)
(* only these bytes of the table.                                            *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_objects [
  "rodata_mld_get_hash_oid44_oid_map_shake256", 0x12c0, 11;
  "rodata_mld_get_hash_oid65_oid_map_shake256", 0x13b4, 11;
  "rodata_mld_get_hash_oid87_oid_map_shake256", 0x14a8, 11]);;

(* ------------------------------------------------------------------------- *)
(* The OID tables under the names of the AArch64 builds, which the theorems  *)
(* of prepare_domain_separation_prefix and of the pre-hash functions use.    *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_objects [
  "mldsa44_prepare_domain_separation_prefix_oid_map", 0x120c, 192;
  "mldsa65_prepare_domain_separation_prefix_oid_map", 0x1300, 192;
  "mldsa87_prepare_domain_separation_prefix_oid_map", 0x13f4, 192]);;
