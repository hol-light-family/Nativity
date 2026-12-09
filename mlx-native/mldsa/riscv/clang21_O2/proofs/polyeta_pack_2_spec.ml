(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyeta_pack_slice_spec.ml";;

let mldsa_pack_image_full leaf bounds frame len rounds =
  let n = mk_small_numeral and e = `e:(32 address_uarch_event)list` in
  let leaf = REWRITE_RULE[LET_DEF;LET_END_DEF] leaf in
  let vs,core = strip_forall(concl leaf) in
  let cond,run = dest_imp core in
  let pred,clauses = dest_abs(el 1 (snd(strip_comb run)))
  and _,post = dest_abs(el 2 (snd(strip_comb run))) in
  let start = hd(conjuncts clauses) and event = last(conjuncts post) in
  let image = `ALL (\(p,bs). bytes_loaded s p bs)
    (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes)` in
  let emit = `trace:int32->int32->num->int32->int32->(32 address_uarch_event)list` in
  let args = [`d:int32`;`a:int32`;`pc:num`;`stackpointer:int32`;`ra:int32`] in
  let size = vsubst[n frame,`frame:num`;n len,`len:num`;list_mk_comb(emit,args),`ev:(32 address_uarch_event)list`]
   `?e2. read events s = APPEND e2 e /\ e2 = ev /\
         memaccess_inbounds e2 [a,1024;d,len;word_sub stackpointer (word frame),frame]
                               [d,len;word_sub stackpointer (word frame),frame]` in
  let actual = vsubst[`[]:(32 address_uarch_event)list`,e] (rhs event) in
  let vars = vs @ [`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`] in
  let stmt = mk_exists(emit,list_mk_forall(vars,
     mk_imp(mk_conj(`aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32`,list_mk_conj(tl(conjuncts cond))),
            list_mk_comb(fst(strip_comb run),
               [`riscv`;mk_abs(pred,subst [image,start] clauses);
                mk_abs(pred,subst [size,event] post);el 3 (snd(strip_comb run))])))) in
  prove(stmt, EXISTS_TAC(list_mk_abs(args,actual)) THEN BETA_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL leaf) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MLDSA_PACK_WEAKEN) THEN CONJ_TAC THENL
     [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC (SPECL [`s:riscvstate`;`pc:num`;`addr_memcpy:num`;`addr_memset:num`;`addr_randombytes:num`]
        MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC actual THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC;APPEND;APPEND_NIL] THEN
      let side = SPEC_ALL bounds in
      let bth = INST [n rounds,`n:num`] side in
      ASSUME_TAC(MP bth (prove(lhand(concl bth),CONV_TAC NUM_REDUCE_CONV))) THEN
      DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA44_POLYETA_PACK_SEGMENT_FULL  = assuming_proofs (fun () ->
  mldsa_polyeta_pack2 rv32im_mldsa_multilevel_O2_load1
    0x4440 44 (layout "mldsa44_polyeta_pack"));;

let MLDSA87_POLYETA_PACK_SEGMENT_FULL  = assuming_proofs (fun () ->
  mldsa_polyeta_pack2 rv32im_mldsa_multilevel_O2_load1
    0x4440 87 (layout "mldsa87_polyeta_pack"));;

let MLDSA_NATIVE_POLYETA_PACK_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pack_image_full MLDSA44_POLYETA_PACK_SEGMENT_FULL
    (SPECL [`n:num`;`mldsa44_polyeta_pack:num`] MLDSA_RV32_ETA2_BOUNDS) 32 96 32);;

let MLDSA_NATIVE_POLYETA_PACK_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  mldsa_pack_image_full MLDSA87_POLYETA_PACK_SEGMENT_FULL
    (SPECL [`n:num`;`mldsa87_polyeta_pack:num`] MLDSA_RV32_ETA2_BOUNDS) 32 96 32);;
