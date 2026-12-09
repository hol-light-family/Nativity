(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "lib/riscv/image_memory.ml";;

needs "lib/riscv/image_exec.ml";;

let mldsa_clang21_O2_lengths = map RISCV_SEGMENT_LENGTH_RULE
  [rv32im_mldsa_multilevel_O2_load0; rv32im_mldsa_multilevel_O2_load1;
   rv32im_mldsa_multilevel_O2_load2; rv32im_mldsa_multilevel_O2_load3];;

let MLDSA_NATIVE_CLANG21_O2_IMAGE_READS =
  RISCV_IMAGE_READS_RULE rv32im_mldsa_multilevel_O2_image mldsa_clang21_O2_lengths;;

(* Split each relocated PT_LOAD once. Keep all 36 relative pointers as
   word(pc + addend) so the caller can instantiate its own load bias. *)
let mldsa_signing_loaded_words =
  let loaded = `ALL (\(a,bs). bytes_loaded s a bs)
    (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)` in
  let ranges = REWRITE_RULE (mldsa_clang21_O2_lengths @
     [rv32im_mldsa_multilevel_O2_image; ALL; ITLIST; bytes_loaded_append;
      LENGTH_SUB_LIST; LENGTH_BYTELIST_OF_NUM; GSYM WORD_ADD; GSYM ADD_ASSOC])
     (ASSUME loaded) in
  map (GEN_ALL o DISCH loaded o CONV_RULE NUM_REDUCE_CONV o
       MATCH_MP RISCV_LOADED_WORD32)
      (filter (can (PART_MATCH lhand RISCV_LOADED_WORD32) o concl)
              (CONJUNCTS ranges));;

let mldsa_signing_slot slot =
  let at_slot th =
    can (find_term ((=) (mk_small_numeral slot))) (lhs (rand (concl(SPEC_ALL th)))) in
  let th = find at_slot mldsa_signing_loaded_words in
  GENL [`s:riscvstate`; `pc:num`; `addr_memcpy:num`; `addr_memset:num`;
        `addr_randombytes:num`] (SPEC_ALL th);;

let MLDSA_NATIVE_CLANG21_O2_GOT_MEMSET = mldsa_signing_slot (layout "got_memset");;

let MLDSA_NATIVE_CLANG21_O2_GOT_MEMCPY = mldsa_signing_slot (layout "got_memcpy");;

let MLDSA_NATIVE_CLANG21_O2_GOT_RANDOMBYTES = mldsa_signing_slot (layout "got_randombytes");;

(* The nth entry is the address of the record for hash ID n+1. Its
   four-byte type field precedes the eleven DER bytes used by the helper. *)
let mldsa_clang21_O2_oid_slots table =
  List.init 12 (fun i -> mldsa_signing_slot (table + 4 * i));;

let MLDSA_NATIVE_CLANG21_O2_OID_SLOTS_44 = mldsa_clang21_O2_oid_slots
    (layout "data_rel_ro__Lswitch_table_mldsa44_prepare_domain_separation_prefix");;

let MLDSA_NATIVE_CLANG21_O2_OID_SLOTS_65 = mldsa_clang21_O2_oid_slots
    (layout "data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix");;

let MLDSA_NATIVE_CLANG21_O2_OID_SLOTS_87 = mldsa_clang21_O2_oid_slots
    (layout "data_rel_ro__Lswitch_table_mldsa87_prepare_domain_separation_prefix");;

(* Index the checked decodes by ELF VA for calls between symbols. *)
let MLDSA_SIGNING_EXEC name (lo,hi) =
  let seg = rv32im_mldsa_multilevel_O2_load1 and va = 0x4440 in
  let bytes = snd(chop_list (lo - va) (dest_list(rhs(concl seg)))) in
  let mc = define_word_list ("rv32im_mldsa_multilevel_O2_" ^ name ^ "_mc")
             (mk_list(fst(chop_list (hi - lo) bytes),`:byte`)) in
  RISCV_IMAGE_EXEC_RULE seg va mc (lo,hi);;
