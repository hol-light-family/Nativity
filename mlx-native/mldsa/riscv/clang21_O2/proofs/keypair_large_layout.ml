(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

let mldsa_large_keypair_layout k l eta size pack unpack packrow term dc pk sk =
  let n=mk_small_numeral and count=k+l in
  let constant th=fst(strip_comb(lhs(concl th))) in
  let at=vsubst[n k,`rows:num`;n l,`cols:num`;n eta,`eta:num`;n size,`pbytes:num`;n count,`count:num`;
    n(256*l),`width:num`;n(size*count),`seclen:num`;n(128+size*l),`s2off:num`;n(size*l),`s1len:num`;
    n(128+size*count),`t0off:num`;n(416*k),`t0len:num`;n(32+320*k),`pklen:num`;n(128+size*count+416*k),`sklen:num`;
    pack,`packfn:(num->int32)->num->byte`;unpack,`unpackfn:(num->byte)->num->int32`;
    constant term,`term:num->bool`;constant dc,`dc:num->num->bool list`;
    constant pk,`pkey:num->num->byte`;constant sk,`skey:num->num->byte`] in
  let termth = prove
 ((at `!seed j. term seed /\ (j<count \/ j=255) ==>
     mld_rej_eta_terminates eta (mld_shake256_stream 66 (mld_keypair_rhoprime rows cols seed+2 EXP 512*val(word j:byte))) /\
     mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (mld_keypair_rhoprime rows cols seed+2 EXP 512*val(word j:byte)))=
       dc seed j`),
  REWRITE_TAC[term;dc;mld_keypair_declass;mld_keypair_terminates;VAL_WORD;DIMINDEX_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV) THEN SIMP_TAC[MOD_LT;ARITH_RULE (at `(j<count \/ j=255) ==> j<256`)]) in

  let layout = prove
 ((at `!sp sk seed s:riscvstate.
    (!r. r<cols ==> read(memory :> bytes(word_add sp (word(32+1024*r)),1024)) s =
         num_of_wordlist(list_of_seq(mld_poly_uniform_eta eta (mld_keypair_rhoprime rows cols seed) (word r)) 256)) /\
    (!r. r<count ==> !j. j<pbytes ==> read(memory :> bytes8(word_add sk (word((128+pbytes*r)+j)))) s =
         packfn (mld_poly_uniform_eta eta (mld_keypair_rhoprime rows cols seed) (word r)) j) ==>
    (!i. i<width ==> read(memory :> bytes32(word_add sp (word(32+4*i)))) s = mld_keypair_s eta rows cols seed i) /\
    (!i. i<seclen ==> read(memory :> bytes8(word_add sk (word(128+i)))) s =
         mld_polyvec_pack pbytes packfn (mld_keypair_s eta rows cols seed) i) /\
    (!r. r<rows ==> !j. j<pbytes ==> read(memory :> bytes8(word_add sk (word((s2off+pbytes*r)+j)))) s =
         mld_polyvec_pack pbytes packfn (mld_keypair_s eta rows cols seed) (s1len+pbytes*r+j))`),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (at `!i. i<seclen ==> read(memory :> bytes8(word_add sk (word(128+i)))) s =
                mld_polyvec_pack pbytes packfn (mld_keypair_s eta rows cols seed) i`) ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE (at `seclen=pbytes*count`)] THEN MATCH_MP_TAC MLDSA_RV32_KEYPAIR_JOIN8 THEN ASM_SIMP_TAC[packrow];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE (at `width=256*cols`)] THEN MATCH_MP_TAC MLDSA_RV32_KEYPAIR_JOIN32 THEN SIMP_TAC[MLD_KEYPAIR_S_COEFF] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_RULE (at `word_add sp (word((32+1024*i)+4*l)):int32 =
      word_add (word_add sp (word(32+1024*i))) (word(4*l))`)] THEN
    MATCH_MP_TAC MLDSA_RV32_READ_POLY_COEFF THEN ASM_SIMP_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE (at `(s2off+pbytes*r)+j=128+(s1len+pbytes*r+j)`)] THEN ASM_SIMP_TAC[ARITH_RULE (at `r<rows /\ j<pbytes ==> s1len+pbytes*r+j<seclen`)]]) in

  let pkt = prove
 ((at `!pk seed s:riscvstate.
    read(memory :> bytes(pk,32)) s = mld_keypair_rho rows cols seed /\
    (!r. r<rows ==> !j. j<320 ==> read(memory :> bytes8(word_add pk (word((32+320*r)+j)))) s =
       mld_polyvec_pack 320 mld_polyt1_pack (mld_polyvec_map mld_poly_power2round_hi
         (mld_keypair_t eta rows cols packfn unpackfn pbytes seed)) (320*r+j)) ==>
    read(memory :> bytes(pk,pklen)) s = num_of_bytelist(list_of_seq(pkey seed) pklen)`),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8;pk;ARITH_RULE (at `pklen=32+320*rows`)] THEN
  MATCH_MP_TAC MLDSA_RV32_KEYPAIR_PK_BYTES THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLDSA_RV32_KEYPAIR_JOIN8 THEN ASM_REWRITE_TAC[]) in

  let skt = prove
 ((at `!sk seed s:riscvstate.
    read(memory :> bytes(sk,32)) s=mld_keypair_rho rows cols seed /\
    read(memory :> bytes(word_add sk (word 32),32)) s=num_of_bytelist(list_of_seq (\j. mld_keypair_seedbuf rows cols seed (96+j)) 32) /\
    read(memory :> bytes(word_add sk (word 64),64)) s=num_of_bytelist(list_of_seq
      (mld_shake256_byte pklen (num_of_bytelist(list_of_seq (pkey seed) pklen))) 64) /\
    (!j. j<seclen ==> read(memory :> bytes8(word_add sk (word(128+j)))) s=
        mld_polyvec_pack pbytes packfn (mld_keypair_s eta rows cols seed) j) /\
    (!r. r<rows ==> !j. j<416 ==> read(memory :> bytes8(word_add sk (word((t0off+416*r)+j)))) s =
       mld_polyvec_pack 416 mld_polyt0_pack (mld_polyvec_map mld_poly_power2round_lo
         (mld_keypair_t eta rows cols packfn unpackfn pbytes seed)) (416*r+j)) ==>
    read(memory :> bytes(sk,sklen)) s = num_of_bytelist(list_of_seq(skey seed) sklen)`),
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_keypair_rho;MLDSA_RV32_KEYPAIR_BYTES_EQ_BYTES8;GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN STRIP_TAC THEN
  MP_TAC(SPECL[(at `sk:int32`);(at `s:riscvstate`);n eta;n k;n l;pack;unpack;n size;(at `seed:num`)]
    MLDSA_RV32_KEYPAIR_SK_BYTES) THEN REWRITE_TAC[GSYM pk;GSYM sk] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE (at `t0len=416*rows`)] THEN MATCH_MP_TAC MLDSA_RV32_KEYPAIR_JOIN8 THEN ASM_REWRITE_TAC[]) in
  termth,layout,pkt,skt;;
