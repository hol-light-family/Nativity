(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "riscv/proofs/base.ml";;

let RISCV_LOADED_WORD32 = prove
 (`!s a n. bytes_loaded s a (bytelist_of_num 4 n)
           ==> read (memory :> bytes32 a) s = word n`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM VAL_EQ] THEN
  REWRITE_TAC[bytes_loaded; LENGTH_BYTELIST_OF_NUM; BYTES32_WBYTES;
              READ_COMPONENT_COMPOSE; VAL_READ_WBYTES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(MP_TAC o AP_TERM `num_of_bytelist`) THEN
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read; NUM_OF_BYTELIST_OF_NUM] THEN
  SIMP_TAC[MOD_LT; READ_BYTES_BOUND_ALT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let RISCV_SEGMENT_LENGTH_RULE def =
  CONV_RULE (RAND_CONV LENGTH_CONV) (AP_TERM `LENGTH:byte list->num` def);;

(* Express the loader predicate as reads of individual bytelist components.
   Evaluate their lengths once, including zero-fill and relocated pointers.
   State-update automation can then prove each read orthogonal to a write
   using just its address range. The byte-list constants stay opaque. *)

let RISCV_IMAGE_READS_RULE image lengths =
  let args,def = strip_forall(concl image) in
  let loaded = mk_comb(`ALL (\(addr,bs). bytes_loaded s addr bs)`,lhs def) in
  GENL (`s:riscvstate`::args)
    ((REWRITE_CONV (lengths @
       [image; ALL; bytes_loaded; ITLIST; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM;
        LENGTH_SUB_LIST; APPEND_NIL; ADD_CLAUSES]) THENC NUM_REDUCE_CONV) loaded);;

(* After ENSURES_INIT_TAC, add the concrete reads to the assumptions.
   Ordinary steps and big steps update those reads when nonoverlap follows
   from the caller's hypotheses. ASM_REWRITE_TAC[reads] then discharges the
   loader predicate at the new state, including the original import values. *)

let RISCV_TRACK_IMAGE_TAC reads =
  FIRST_ASSUM(fun th ->
    let eq = PART_MATCH lhs reads (concl th) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(EQ_MP eq th)));;

(* Recover the same ALL predicate as an assumption for a later call.
   The original predicate identifies the image and import arguments.
   Each component read must be established at the requested state. *)

let RISCV_RESTORE_IMAGE_TAC reads state =
  let _,eq = strip_forall(concl(SPEC state reads)) in
  let loaded = rator(lhs eq) in
  FIRST_ASSUM(fun th ->
    let original = PART_MATCH lhs reads (concl th) in
    let image = rand(lhs(concl original)) in
    SUBGOAL_THEN (mk_comb(loaded,image)) ASSUME_TAC THENL
      [GEN_REWRITE_TAC I [reads] THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]);;
