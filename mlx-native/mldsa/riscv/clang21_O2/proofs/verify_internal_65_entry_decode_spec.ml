(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_entry_memcpy_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_decode_spec.ml";;

(* The entry frame covers its own spills. Both decode paths can use
   another 32 bytes below the 32-byte-aligned local SP. *)
let MLDSA_VERIFY_ENTRY_DECODE_TAC entry decode local_sp
    (entry_pc,decode_pc,entry_size,z_offset,c_offset) =
  let size = entry_size + 32 in
  let bottom = `bottom:int32` in
  let wordnum n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let add a n = list_mk_icomb "word_add" [a;wordnum n]
  and sub a n = list_mk_icomb "word_sub" [a;wordnum n] in
  let incoming = add bottom size in
  let local = mk_comb(rator(lhs(snd(strip_forall(concl local_sp)))),incoming) in
  let mask = prove
   (`!w:int32. aligned 16 w ==>
       word_and w (word 0xffffffe0) = w \/
       word_and w (word 0xffffffe0) = word_sub w (word 16)`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(BITBLAST_RULE
     `word_and w (word 15):int32=word 0 ==>
      word_and w (word 0xffffffe0)=w \/
      word_and w (word 0xffffffe0)=word_sub w (word 16)`) THEN
    UNDISCH_TAC `aligned 16 (w:int32)` THEN REWRITE_TAC[aligned;DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`w:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]) in
  let offset a b = WORD_RULE(mk_eq(a,b)) in
  let down = offset (sub (add bottom 64) 16) (add bottom 48) in
  let cases = prove
   (mk_imp(list_mk_icomb "aligned" [`16`;incoming],
          mk_disj(mk_eq(local,add bottom 64),mk_eq(local,add bottom 48))),
    DISCH_TAC THEN
    REWRITE_TAC[local_sp;offset (sub incoming (entry_size-32)) (add bottom 64)] THEN
    MATCH_MP_TAC (REWRITE_RULE[down] (SPEC (add bottom 64) mask)) THEN
    ALIGNED_WORD_EXTENDED_TAC) in
  let choose name th =
    X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th)))))
                 (LABEL_TAC name) th in
  let exec = MLDSA_SIGNING_EXEC ("verify_entry_decode_" ^ string_of_int entry_pc)
                                (entry_pc,decode_pc) in
  let imports = [`mc:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let args = [`pc:num`;incoming;`ra:int32`;`sg:int32`;`m:int32`;`ml:int32`;
              `pre:int32`;`pl:int32`;`pk:int32`;`ext:int32`] in
  let regs = map (fun i -> mk_var("r" ^ string_of_int i,`:int32`)) (0--9) in
  let values = [`ctilde:num`;`packed:num->byte`;`mf:num`;`mr:num`] in
  let geometry off =
    map (fun (a,b) -> offset a b)
      ([sub incoming size,bottom;sub incoming entry_size,add bottom 32;
        add (add bottom off) z_offset,add bottom (off+z_offset);
        add (add bottom off) c_offset,add bottom (off+c_offset);
        sub (add bottom off) 16,add bottom (off-16);
        sub (add bottom off) 32,add bottom (off-32)] @
       map (fun n -> sub incoming n,add bottom (size-n)) (map (fun i -> 4*i) (1--11))) in
  let run off =
    let tidy = [LET_DEF;LET_END_DEF;C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] @ geometry off in
    let solve_layout =
      ASM_REWRITE_TAC(ALL::ALLPAIRS::NONOVERLAPPING_CLAUSES::tidy) THEN
      REPEAT CONJ_TAC THEN FIRST
        [ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC; NONOVERLAPPING_TAC THEN NO_TAC] in
    MP_TAC(SPECL args (MATCH_MP (SPECL imports entry)
      (ASSUME `memcpy_full_contract mc ea el ev`))) THEN
    ANTS_TAC THENL [solve_layout;DISCH_THEN(choose "prologue")] THEN
    MP_TAC(SPECL [`pc:num`;add bottom off;`sg:int32`;`bad:bool`] decode) THEN
    ANTS_TAC THENL [solve_layout;DISCH_THEN(choose "norm")] THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC tidy THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`mf:num`;`mr:num`]
       MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
      ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    REMOVE_THEN "prologue" (MP_TAC o SPECL (`read events s0`::values @ regs)) THEN
    ASM_REWRITE_TAC tidy THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    REMOVE_THEN "norm" (MP_TAC o SPECL
      [`read events s1`;`packed:num->byte`;`val(mc:int32)`;`mf:num`;`mr:num`]) THEN
    ASM_REWRITE_TAC tidy THEN RISCV_BIGSTEP_TAC exec "s2" THEN
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS `s2:riscvstate` THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tidy THEN REPEAT CONJ_TAC THEN
    FIRST [MLDSA_SIGNING_TRACE_TAC THEN NO_TAC;
           (REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
            DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC) THEN NO_TAC;
           MONOTONE_MAYCHANGE_TAC THEN NO_TAC;
           W(fun (_,g) -> failwith (string_of_term g))] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `pc:num` THEN
  WORD_FORALL_OFFSET_TAC size THEN X_GEN_TAC bottom THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(ALL::NONOVERLAPPING_CLAUSES::geometry 48) THEN STRIP_TAC THEN
  MP_TAC cases THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
    [run 64;run 48];;

let MLDSA_VERIFY_INTERNAL_65_ENTRY_AND_DECODE_Z_STMT =
 `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
    !pc incoming ra sg m ml pre pl pk ext bad.
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\ aligned 4 mc /\ aligned 16 incoming /\ aligned 4 ra /\
    ALL (nonoverlapping (word_sub incoming (word 0x9d20),0x9d20))
      [word pc,libmldsa_size;sg,3309;ea,el;pk,1952;m,val ml;pre,val pl]
    ==> ?delta. !e ctilde packed mf mr r0 r1 r2 r3 r4 r5 r6 r7 r8 r9.
    (bad <=> ~(mld_polyvec_chknorm 5
        (mld_polyvec_unpack 640 mld_polyz_unpack_19 packed) (word 524092) = word 0))
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
           read PC s = word(pc + mldsa65_verify_internal) /\ read SP s = incoming /\
           read RA s = ra /\ C_ARGUMENTS [sg;m;ml;pre;pl;pk;ext] s /\
           read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\
           read S3 s = r3 /\ read S4 s = r4 /\ read S5 s = r5 /\
           read S6 s = r6 /\ read S7 s = r7 /\ read S8 s = r8 /\
           read S9 s = r9 /\
           read (memory :> bytes(sg,48)) s = ctilde /\
           (!j. j<3200 ==> read (memory :> bytes8(word_add (word_add sg (word 48)) (word j))) s = packed j) /\
           read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let sp = mldsa_verify65_local_sp incoming in
           ALL (\(a,b). bytes_loaded s a b)
             (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) mf mr) /\
           read PC s = word(if bad then pc+0xf948 else pc+0xf5a4) /\
           read SP s = sp /\
           read S0 s = incoming /\ read S1 s = word 0xfffffffa /\ read S2 s = pk /\
           read S3 s = sg /\ read S4 s = m /\ read S5 s = ml /\
           read S6 s = pl /\ read S7 s = pre /\ read S8 s = ext /\
           read S9 s = r9 /\
           read (memory :> bytes32(word_sub incoming (word 4))) s = ra /\
           read (memory :> bytes32(word_sub incoming (word 8))) s = r0 /\
           read (memory :> bytes32(word_sub incoming (word 12))) s = r1 /\
           read (memory :> bytes32(word_sub incoming (word 16))) s = r2 /\
           read (memory :> bytes32(word_sub incoming (word 20))) s = r3 /\
           read (memory :> bytes32(word_sub incoming (word 24))) s = r4 /\
           read (memory :> bytes32(word_sub incoming (word 28))) s = r5 /\
           read (memory :> bytes32(word_sub incoming (word 32))) s = r6 /\
           read (memory :> bytes32(word_sub incoming (word 36))) s = r7 /\
           read (memory :> bytes32(word_sub incoming (word 40))) s = r8 /\
           read (memory :> bytes32(word_sub incoming (word 44))) s = r9 /\
           read (memory :> bytes(word_add sp (word 0x9860),48)) s = ctilde /\
           (!j. j<3200 ==> read (memory :> bytes8(word_add (word_add sg (word 48)) (word j))) s = packed j) /\
           read (memory :> bytes(ea,el)) s = ev /\
           (!j. j<1280 ==>
             read (memory :> bytes32(word_add (word_add sp (word 0x8420)) (word(4*j)))) s =
             mld_polyvec_unpack 640 mld_polyz_unpack_19 packed j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta [sg,3309;ea,el;word(pc + got_memcpy),4;word_sub incoming (word 0x9d20),0x9d20]
                                   [word_sub incoming (word 0x9d20),0x9d20])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9] ,,
       MAYCHANGE [memory :> bytes(word_sub incoming (word 0x9d20),0x9d20)])`;;

let MLDSA_VERIFY_INTERNAL_65_ENTRY_AND_DECODE_Z = assume_spec MLDSA_VERIFY_INTERNAL_65_ENTRY_AND_DECODE_Z_STMT;;
