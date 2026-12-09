(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/lib/cbd_coeff.ml";;
needs "mlkem/riscv/lib/mlkem_native.ml";;
needs "lib/riscv/image_lift.ml";;

let RV32_CBD_INPUT_BYTE = prove
 (`!a l j s:riscvstate. j < LENGTH l /\
    read(memory :> bytes(a,LENGTH l)) s = num_of_bytelist l
    ==> read(memory :> bytes8(word_add a (word j))) s = EL j l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  MP_TAC(SPECL [`l:byte list`;`j:num`] BYTES_NUM_OF_BYTELIST_BYTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check(is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `256 = 2 EXP (8*1)`;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `j<n ==> MIN (n-j) 1 = 1`; READ_BYTES_BYTES8]);;

let RV32_CBD_INPUT_BIT = prove
 (`!l k. k < 8 * LENGTH l ==>
    bitval(bit (k MOD 8) (EL (k DIV 8) l)) = (num_of_bytelist l DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_VAL; GSYM BITVAL_ODD] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL[`l:byte list`;`k DIV 8`;`k MOD 8`] BYTES_BYTELIST_BIT) THEN
  REWRITE_TAC[ARITH_RULE `8*(k DIV 8)+k MOD 8 = k`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let RV32_CBD_FIPS_COEFF_RULE eta cong =
  let n = mk_small_numeral and size = 64*eta in
  let at = vsubst[n eta,`eta:num`;n size,`size:num`] in
  let norm = REWRITE_CONV[MULT_ASSOC; NSUM_LT_2; NSUM_LT_3; ADD_CLAUSES] THENC
             DEPTH_CONV (NUM_MULT_CONV ORELSEC NUM_ADD_CONV) in
  prove(at `!l i. LENGTH l = size /\ i < 256 ==>
    (ival(rv32_cbd_coeff eta (\j. EL j l) i) == coeff i (mlkem_cbd eta l)) (mod &3329) /\
    abs(ival(rv32_cbd_coeff eta (\j. EL j l) i)) <= &eta`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC cong THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[rv32_cbd_coeff; LET_DEF; LET_END_DEF; IWORD_INT_SUB; GSYM WORD_IWORD] THEN
    CONV_TAC norm THEN
    MAP_EVERY (fun j ->
      let idx = if j=0 then at `(2*eta)*i` else vsubst[n j,`j:num`](at `(2*eta)*i+j`) in
      let th = CONV_RULE norm (SPECL[`l:byte list`;idx] RV32_CBD_INPUT_BIT) in
      MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) (0--(2*eta-1)) THEN REFL_TAC);;

let RV32_CBD2_FIPS_COEFF = RV32_CBD_FIPS_COEFF_RULE 2 MLKEM_NATIVE_CBD2_CONG;;
let RV32_CBD3_FIPS_COEFF = RV32_CBD_FIPS_COEFF_RULE 3 MLKEM_NATIVE_CBD3_CONG;;


let RV32_CBD_FIPS_IMAGE_RULE image loaded eta machine coeff =
  let size = 64*eta in
  let at = vsubst[mk_small_numeral eta,`eta:num`;mk_small_numeral size,`size:num`;
                  mk_small_numeral(layout("mlkem_poly_cbd"^string_of_int eta)),`entry:num`] in
  let specs = (at o vsubst[image,`image:num->num->num->num->(int32#byte list)list`])
   `?f. !e (r:int32) a l pc mc mf mr ra.
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 2 r /\ aligned 4 ra /\ LENGTH l = size /\
    ALL (nonoverlapping (r,512)) [word pc,libmlkem_size; a,size]
    ==> ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) ((image:num->num->num->num->(int32#byte list)list) pc mc mf mr) /\
            read PC s = word(pc+entry) /\ C_ARGUMENTS [r;a] s /\ read RA s = ra /\
            read(memory :> bytes(a,size)) s = num_of_bytelist l /\ read events s = e)
       (\s. read PC s = ra /\
            (!i. i < 256 ==>
                let x = ival(read(memory :> bytes16(word_add r (word(2*i)))) s) in
                (x == coeff i (mlkem_cbd eta l)) (mod &3329) /\ abs x <= &eta) /\
            (?es. read events s = APPEND es e /\ es = f r a pc ra /\
                  memaccess_inbounds es [a,size] [r,512]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512)])` in
  prove(specs,
    X_CHOOSE_THEN `f:int32->int32->num->int32->(32 address_uarch_event)list`
      (LABEL_TAC "machine") machine THEN EXISTS_TAC `f:int32->int32->num->int32->(32 address_uarch_event)list` THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "machine" (MP_TAC o SPECL[`e:(32 address_uarch_event)list`;`r:int32`;`a:int32`;
                                        `\j. EL j (l:byte list)`;`pc:num`;`ra:int32`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[TAUT `A /\ B /\ C ==> D <=> C ==> A /\ B ==> D`]
                                               ENSURES_PREPOSTCONDITION_THM) th)) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONJ_TAC THENL
     [X_GEN_TAC `s:riscvstate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(SPECL[`s:riscvstate`;`pc:num`;`mc:num`;`mf:num`;`mr:num`]
                          loaded) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RV32_CBD_INPUT_BYTE THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `s:riscvstate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[coeff];
        ASM_MESON_TAC[]]]);;
