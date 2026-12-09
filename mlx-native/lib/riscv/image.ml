(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

let RISCV_BYTES_LOADED_NUM = prove
 (`!s a l. bytes_loaded s a l
           ==> read (memory :> bytes(a,LENGTH l)) s = num_of_bytelist l`,
  REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
  MESON_TAC[NUM_OF_BYTELIST_OF_NUM_EQ; READ_BYTES_BOUND_ALT]);;

(* Given the byte-list definitions of an executable PT_LOAD and a function,
   prove that loading the segment at word(load_bias + segment_va) loads the
   function at word(load_bias + lo), with four-byte alignment at both PCs.
   The ELF symbol occupies [lo,hi) in virtual addresses. SUB_LIST_CONV
   computes the slice in HOL and TRANS checks it against the function body.
   Check the full symbol size too, since SUB_LIST truncates at end of list. *)

let RISCV_SEGMENT_CODE_RULE segment_def segment_va mc_def (lo,hi) =
  if lo < segment_va || hi <= lo ||
     hi - lo <> length(dest_list(rhs(concl mc_def))) then
    failwith "RISCV_SEGMENT_CODE_RULE: invalid symbol extent" else
  let va = mk_small_numeral segment_va
  and offset = mk_small_numeral (lo - segment_va)
  and size = mk_small_numeral (hi - lo)
  and bias = `load_bias:num` and s = `s:riscvstate` in
  let add = mk_binop `(+):num->num->num` in
  let pc = mk_comb(`word:num->int32`,add bias va) in
  let th = ISPECL [s; pc; lhs(concl segment_def); offset; size]
                  aligned_bytes_loaded_sub_list in
  let slice = rand(rand(concl th)) in
  let bytes = (RAND_CONV (REWR_CONV segment_def) THENC SUB_LIST_CONV) slice in
  let body = TRANS bytes (SYM mc_def)
  and aligned_offset = EQT_ELIM(DIVIDES_CONV(rand(lhand(concl th)))) in
  GENL [s; bias]
    (REWRITE_RULE [body; aligned_offset; GSYM WORD_ADD; GSYM ADD_ASSOC;
                   NUM_ADD_CONV (add va offset)] th);;

(* An unmodified executable PT_LOAD follows directly from the relocated image
   constructor. The slice checker subsequently establishes individual entries. *)
let RISCV_EXECUTABLE_LOADED_RULE image_def segment_def address =
  let fn = fst(strip_comb(lhs(snd(strip_forall(concl image_def))))) in
  let stmt = vsubst [fn,`image:num->num->num->num->(int32#byte list)list`;
                     lhs(concl segment_def),`code:byte list`;mk_small_numeral address,`offset:num`]
    `!s load_bias addr_memcpy addr_memset addr_randombytes.
       4 divides load_bias /\ ALL (\(a,bs). bytes_loaded s a bs)
          ((image:num->num->num->num->(int32#byte list)list)
             load_bias addr_memcpy addr_memset addr_randombytes)
       ==> aligned_bytes_loaded s (word(load_bias+offset)) code` in
  prove(stmt,REWRITE_TAC[image_def;ALL;aligned_bytes_loaded_word] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_ADD THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV);;
