(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_ntt_k4_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203.ml";;

(* The machine NTT acts on signed representatives. For each polynomial
   supply its initial representatives from memory and pass its congruence
   to the FIPS NTT. The trace stays independent of sigma and the nonce. *)
let RV32_KEYPAIR_NTT_CBD_RULE k full =
  let at = vsubst[mk_small_numeral k,`k:num`;mk_small_numeral(512*k),`size:num`;
    mk_small_numeral(layout("mlkem" ^ string_of_int(256*k) ^ "_polyvec_ntt")),`entry:num`] in
  let claim = at
   `?f. !e a eta sd off pc mc mf mr sp ra.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 ra /\ aligned 2 a /\
      PAIRWISE nonoverlapping [a,size;word_sub sp (word 48),48;word pc,libmlkem_size] ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc mf mr) /\
            read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\ C_ARGUMENTS [a] s /\
            (!j i. j < k /\ i < 256 ==>
              let v = ival(read(memory :> bytes16(word_add a (word(512*j+2*i)))) s) in
              (v == coeff i (mlkem_cbd eta (mlkem_prf eta sd (word(off+j))))) (mod &3329) /\
              abs v <= &8191) /\ read events s = e)
       (\s. read PC s = ra /\
            (!j i. j < k /\ i < 256 ==>
              let v = ival(read(memory :> bytes16(word_add a (word(512*j+2*i)))) s) in
              (v == mlkem_ntt (mlkem_cbd eta (mlkem_prf eta sd (word(off+j)))) i) (mod &3329) /\
              abs v <= &23594) /\
            (?es. read events s = APPEND es e /\ es = f a pc (word_sub sp (word 48)) ra /\
              memaccess_inbounds es [a,size;word(pc+rodata_mlk_zetas),256;word_sub sp (word 48),48]
                                    [a,size;word_sub sp (word 48),48]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [memory :> bytes(a,size);memory :> bytes(word_sub sp (word 48),48)])` in
  let x = `\n. read(memory :> bytes16(word_add a (word(2*n)))) (s0:riscvstate)` in
  let pos = ARITH_RULE `2*(256*j+n) = 512*j+2*n` in
  prove(claim,
    let f = mk_var("f",type_of(fst(dest_exists(concl full)))) in
    X_CHOOSE_THEN f (LABEL_TAC "ntt") full THEN EXISTS_TAC f THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ENSURES_INIT_TAC "s0" THEN
    REMOVE_THEN "ntt" (MP_TAC o SPECL[`e:(32 address_uarch_event)list`;`a:int32`;x;`pc:num`;`mc:num`;
                                      `mf:num`;`mr:num`;`sp:int32`;`ra:int32`]) THEN
    ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:riscvstate`) THEN
    ASM_REWRITE_TAC[pos] THEN MATCH_MP_TAC (REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    X_GEN_TAC `s:riscvstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`;`i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (free_in `forward_ntt` o concl)) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`n:num`] o
          check(free_in `mlkem_cbd` o concl)) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLKEM_NATIVE_NTT_CONG THEN
      EXISTS_TAC `\n. read(memory :> bytes16(word_add a (word(512*j+2*n)))) (s0:riscvstate)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MESON_TAC[IN_MLKEM_RQ;MLKEM_CBD_IN_RQ];
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`n:num`] o
          check(free_in `mlkem_cbd` o concl)) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ASM_MESON_TAC[]]);;

let RV32_KEYPAIR_NTT_CBD_K2 = assuming_proofs (fun () ->
  RV32_KEYPAIR_NTT_CBD_RULE 2 MLKEM_NATIVE_POLYVEC_NTT_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_KEYPAIR_NTT_CBD_K3 = assuming_proofs (fun () ->
  RV32_KEYPAIR_NTT_CBD_RULE 3 MLKEM_NATIVE_POLYVEC_NTT_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
let RV32_KEYPAIR_NTT_CBD_K4 = assuming_proofs (fun () ->
  RV32_KEYPAIR_NTT_CBD_RULE 4 MLKEM_NATIVE_POLYVEC_NTT_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;
