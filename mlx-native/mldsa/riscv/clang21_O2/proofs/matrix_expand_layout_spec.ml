(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_layout_spec.ml";;

let mldsa_matrix_layout k l =
  let at=vsubst[mk_small_numeral k,`rows:num`;mk_small_numeral l,`cols:num`;mk_small_numeral(256*k*l),`count:num`] in
  prove
 (at `!mat rho s:riscvstate.
    (!r c. r<rows /\ c<cols ==>
      read(memory :> bytes(word_add mat (word(1024*(cols*r+c))),1024)) s =
         num_of_wordlist(list_of_seq (mld_poly_uniform(mld_matrix_seed rho r c)) 256))
    ==> !i. i<count ==> read(memory :> bytes32(word_add mat (word(4*i)))) s=mld_polyvec_matrix_expand cols rho i`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `p=i DIV 256` THEN ABBREV_TAC `k=i MOD 256` THEN
  ABBREV_TAC(at `r=p DIV cols`) THEN ABBREV_TAC(at `c=p MOD cols`) THEN
  SUBGOAL_THEN(at `r<rows /\ c<cols /\ k<256 /\ cols*r+c=p /\ 256*p+k=i`) STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r";"c";"k";"p"] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN(at `mld_polyvec_matrix_expand cols rho i=mld_poly_uniform(mld_matrix_seed rho r c) k`) SUBST1_TAC THENL
   [ASM_REWRITE_TAC[mld_polyvec_matrix_expand];ALL_TAC] THEN
  SUBGOAL_THEN(at `word_add mat (word(4*i)):int32=word_add (word_add mat (word(1024*(cols*r+c)))) (word(4*k))`) SUBST1_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC MLDSA_RV32_READ_POLY_COEFF THEN ASM_SIMP_TAC[ETA_AX]);;

let MLDSA65_MATRIX_LAYOUT  = assuming_proofs (fun () ->
  mldsa_matrix_layout 6 5);;

let MLDSA87_MATRIX_LAYOUT  = assuming_proofs (fun () ->
  mldsa_matrix_layout 8 7);;

let MLDSA_RV32_MATRIX_SEED34_BYTES_STMT =
 `!s:riscvstate p rho row col. row<256 /\ col<256 /\ read(memory :> bytes(p,32)) s=rho /\
    read(memory :> bytes8(word_add p (word 32))) s=word col /\
    read(memory :> bytes8(word_add p (word 33))) s=word row ==>
    read(memory :> bytes(p,34)) s=mld_matrix_seed rho row col`;;

let MLDSA_RV32_MATRIX_SEED34_BYTES = assume_spec MLDSA_RV32_MATRIX_SEED34_BYTES_STMT;;
