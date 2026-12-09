(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

(* Turn bytes at a concrete VA in the read-only segment into a caller
   memory read. The segment bytes and load bias come from the loader. *)
let MLDSA_PREFIX_LOAD0_STMT =
 `!s pc mc mf mr. ALL (\(a,bs). bytes_loaded s a bs)
     (rv32im_mldsa_multilevel_O2_image pc mc mf mr)
     ==> bytes_loaded s (word pc) rv32im_mldsa_multilevel_O2_load0`;;

let MLDSA_PREFIX_LOAD0 = assume_spec MLDSA_PREFIX_LOAD0_STMT;;

let MLDSA_PREFIX_LOADED_BYTES_STMT =
 `!s a bs. bytes_loaded s a bs
     ==> read (memory :> bytes(a,LENGTH bs)) s = num_of_bytelist bs`;;

let MLDSA_PREFIX_LOADED_BYTES = assume_spec MLDSA_PREFIX_LOADED_BYTES_STMT;;

let MLDSA_PREFIX_TABLE_BYTES offset size =
  let l = rv32im_mldsa_multilevel_O2_load0 in
  let slice = ISPECL [`s:riscvstate`; `word pc:int32`; lhs(concl l);
                      mk_small_numeral offset; mk_small_numeral size]
                     BYTES_LOADED_SUB_LIST in
  let bytes = (RAND_CONV (REWR_CONV l) THENC SUB_LIST_CONV) (rand(rand(concl slice))) in
  let th = MATCH_MP MLDSA_PREFIX_LOADED_BYTES (REWRITE_RULE[bytes; GSYM WORD_ADD]
              (MP slice (UNDISCH(SPEC_ALL MLDSA_PREFIX_LOAD0)))) in
  let value = CONV_RULE
    (LAND_CONV (ONCE_DEPTH_CONV LENGTH_CONV) THENC
     RAND_CONV (REWRITE_CONV[num_of_bytelist] THENC
                DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) th in
  (* Discharge the image hypothesis by its term: the other hypotheses of
     value are the closed contracts of the two lemmas above. *)
  let image = lhand(concl(SPEC_ALL MLDSA_PREFIX_LOAD0)) in
  GENL [`s:riscvstate`; `pc:num`; `mc:num`; `mf:num`; `mr:num`]
    (DISCH image value);;

let MLDSA_PREFIX_TABLE_WORD_STMT =
 `!a v (s:riscvstate). read (memory :> bytes(a,4)) s = v
     ==> read (memory :> bytes32 a) s = word v`;;

let MLDSA_PREFIX_TABLE_WORD = assume_spec MLDSA_PREFIX_TABLE_WORD_STMT;;

let mldsa_prefix_jump_words table =
  List.init 13 (fun i ->
    let slot = MLDSA_PREFIX_TABLE_BYTES (table + 4*i) 4 in
    let args,body = strip_forall(concl slot) in
    let read = UNDISCH(SPEC_ALL slot) in
    GENL args (DISCH (lhand body) (MATCH_MP MLDSA_PREFIX_TABLE_WORD read)));;

(* Each read is the 11 bytes copied by the corresponding memcpy call,
   with the model`s DER encoding on the right of the equality. *)
let mldsa_prefix_oid_bytes records =
  List.init 12 (fun i ->
    let id = mk_small_numeral (i+1) in
    let oid = (REWRITE_CONV[mld_prehash_oid] THENC NUM_REDUCE_CONV)
                (mk_comb(`mld_prehash_oid`, id)) in
    let value = (RAND_CONV (REWR_CONV oid) THENC REWRITE_CONV[num_of_bytelist] THENC
                 DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)
                  (mk_comb(`num_of_bytelist`,lhs(concl oid))) in
    let read = MLDSA_PREFIX_TABLE_BYTES (records + 4 + 16*i) 11 in
    let args,body = strip_forall(concl read) in
    GENL args (DISCH (lhand body) (TRANS (UNDISCH(SPEC_ALL read)) (SYM value))));;
