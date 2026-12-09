(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas for the restatement of the signing functions in the form of the    *)
(* AArch64 builds (mldsa/riscv/lib/api_restate.ml) that do not depend on the *)
(* parameter set. The import form states the inputs as byte lists and the    *)
(* message representative as rv32_mldsa_mu, the AArch64 form as numbers read *)
(* from memory and mld_sign_mu; the lemmas relate the two, and give the      *)
(* bounds and lengths that the postconditions need.                          *)
(* MLD_RV32_SIGN_MU_INTERNAL and MLD_RV32_PREHASH_OID_12 are for the FIPS204 *)
(* theorems (signing_fips204_NN_proof.ml).                                   *)
(* ========================================================================= *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_common.ml";;
needs "mldsa/lib/mldsa_native_sk_cong.ml";;
needs "mldsa/lib/mldsa_native_fips204_sample.ml";;
needs "mldsa/riscv/lib/api_restate.ml";;

let MLD_RV32_NUM_OF_BYTELIST_SEQ_LT = prove
 (`!(f:num->byte) n. num_of_bytelist(list_of_seq f n) < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `list_of_seq (f:num->byte) n` NUM_OF_BYTELIST_BOUND) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ]);;

let MLD_RV32_NUM_OF_BYTELIST_LT_256 = prove
 (`!l. LENGTH l = 32 ==> num_of_bytelist l < 2 EXP 256`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `l:byte list` NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let MLD_RV32_BYTELIST_INV_32_64 = prove
 (`(!x. x < 2 EXP 256 ==> num_of_bytelist(bytelist_of_num 32 x) = x) /\
   (!x. x < 2 EXP 512 ==> num_of_bytelist(bytelist_of_num 64 x) = x)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MLD_RV32_BYTELIST_OF_NUM_INV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[]);;

let MLD_RV32_SK_RHO = prove
 (`!(skb:num->byte) n.
      32 <= n ==> mld_sk_rho (\i. EL i (list_of_seq skb n)) = mld_sk_rho skb`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_RHO_CONG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC EL_LIST_OF_SEQ THEN
  ASM_ARITH_TAC);;

let MLD_RV32_SIGN_MU = prove
 (`!ext (skb:num->byte) n mlen m prelen pre.
      128 <= n /\ m < 2 EXP (8 * mlen) /\ pre < 2 EXP (8 * prelen) /\
      (~(ext = word 0) ==> 64 <= mlen)
      ==> num_of_bytelist(rv32_mldsa_mu ext (list_of_seq skb n)
                            (bytelist_of_num mlen m)
                            (bytelist_of_num prelen pre)) =
          if ext = word 0 then mld_sign_mu (\j. skb(64 + j)) prelen pre mlen m
          else m MOD 2 EXP 512`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[RV32_MLDSA_MU_SIGN_MU; LENGTH_BYTELIST_OF_NUM] THEN
    ASM_SIMP_TAC[MLD_RV32_BYTELIST_OF_NUM_INV] THEN
    SUBGOAL_THEN
     `mld_sign_mu (\j. EL (64 + j) (list_of_seq (skb:num->byte) n))
                  prelen pre mlen m =
      mld_sign_mu (\j. skb(64 + j)) prelen pre mlen m`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLD_SIGN_MU_CONG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC EL_LIST_OF_SEQ THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MLD_RV32_BYTELIST_OF_NUM_INV THEN
      REWRITE_TAC[mld_sign_mu; MLD_RV32_NUM_OF_BYTELIST_SEQ_LT]];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[rv32_mldsa_mu] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MLD_RV32_SLICE_BYTELIST; NUM_OF_BYTELIST_OF_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let MLD_RV32_SIGN_MU_LISTS = prove
 (`!(skb:num->byte) n ml prel.
      128 <= n
      ==> num_of_bytelist(rv32_mldsa_mu (word 0) (list_of_seq skb n) ml prel) =
          mld_sign_mu (\j. skb(64 + j)) (LENGTH prel) (num_of_bytelist prel)
                      (LENGTH ml) (num_of_bytelist ml)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RV32_MLDSA_MU_SIGN_MU] THEN
  SUBGOAL_THEN
   `mld_sign_mu (\j. EL (64 + j) (list_of_seq (skb:num->byte) n))
                (LENGTH(prel:byte list)) (num_of_bytelist prel)
                (LENGTH(ml:byte list)) (num_of_bytelist ml) =
    mld_sign_mu (\j. skb(64 + j)) (LENGTH prel) (num_of_bytelist prel)
                (LENGTH ml) (num_of_bytelist ml)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLD_SIGN_MU_CONG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC EL_LIST_OF_SEQ THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MLD_RV32_BYTELIST_OF_NUM_INV THEN
    REWRITE_TAC[mld_sign_mu; MLD_RV32_NUM_OF_BYTELIST_SEQ_LT]]);;

let MLD_RV32_SIGN_MU_PURE = prove
 (`!(skb:num->byte) n mlen m ctxlen c.
      128 <= n /\ m < 2 EXP (8 * mlen)
      ==> num_of_bytelist(rv32_mldsa_mu (word 0) (list_of_seq skb n)
            (bytelist_of_num mlen m)
            (CONS (word 0) (CONS (word ctxlen) (bytelist_of_num ctxlen c)))) =
          mld_sign_mu (\j. skb(64 + j)) (2 + ctxlen)
            (num_of_bytelist
              (mld_domain_separation_prefix 0 (bytelist_of_num ctxlen c) []))
            mlen m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLD_RV32_SIGN_MU_LISTS; LENGTH_BYTELIST_OF_NUM;
               MLD_RV32_BYTELIST_OF_NUM_INV] THEN
  REWRITE_TAC[mld_domain_separation_prefix; LENGTH;
              LENGTH_BYTELIST_OF_NUM] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* As MLD_RV32_SIGN_MU_PURE, for the term that the definition of the pure
   signing function gives, before LENGTH cl is rewritten: otherwise the
   simplifier rewrites the term with MLD_RV32_SIGN_MU_LISTS first. *)

let MLD_RV32_SIGN_MU_PURE_LENGTH = prove
 (`!(skb:num->byte) n mlen m cl.
      128 <= n /\ m < 2 EXP (8 * mlen)
      ==> num_of_bytelist(rv32_mldsa_mu (word 0) (list_of_seq skb n)
            (bytelist_of_num mlen m)
            (CONS (word 0) (CONS (word(LENGTH cl)) cl))) =
          mld_sign_mu (\j. skb(64 + j)) (2 + LENGTH cl)
            (num_of_bytelist(mld_domain_separation_prefix 0 cl []))
            mlen m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLD_RV32_SIGN_MU_LISTS; LENGTH_BYTELIST_OF_NUM;
               MLD_RV32_BYTELIST_OF_NUM_INV] THEN
  REWRITE_TAC[mld_domain_separation_prefix; LENGTH] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let MLD_RV32_PREHASH_APPEND = prove
 (`!h ctxlen c pl.
      ~(h = 0)
      ==> APPEND (CONS (word 1)
                   (CONS (word ctxlen) (bytelist_of_num ctxlen c)))
                 (APPEND (mld_prehash_oid h) pl) =
          mld_domain_separation_prefix h (bytelist_of_num ctxlen c) pl`,
  SIMP_TAC[mld_domain_separation_prefix; APPEND; LENGTH_BYTELIST_OF_NUM]);;

let MLD_RV32_PREFIX_LEN_EQ_0 = prove
 (`!h ctxlen phlen.
      mld_domain_separation_prefix_length h ctxlen phlen = 0 <=>
      255 < ctxlen \/ ~(h = 0) /\ ~mld_prehash_valid h phlen`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mld_domain_separation_prefix_length] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ARITH_TAC);;

let MLD_RV32_PREFIX_ERR = prove
 (`!h ctxlen phlen.
      (h = 0 \/ mld_domain_separation_prefix_length h ctxlen phlen = 0) <=>
      h = 0 \/ 255 < ctxlen \/ ~mld_prehash_valid h phlen`,
  REWRITE_TAC[MLD_RV32_PREFIX_LEN_EQ_0] THEN CONV_TAC TAUT);;

let MLD_RV32_VALID_NZ = prove
 (`!h l. mld_prehash_valid h l ==> (h = 0 <=> F)`,
  REWRITE_TAC[mld_prehash_valid] THEN ARITH_TAC);;

let MLD_RV32_VALID_12_64 = prove
 (`mld_prehash_valid 12 64 <=> T`,
  REWRITE_TAC[mld_prehash_valid; mld_prehash_length] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let MLD_RV32_MLDSA_H_BYTELIST = prove
 (`!mlen m.
      m < 2 EXP (8 * mlen)
      ==> mldsa_h (bytelist_of_num mlen m) 64 =
          bytelist_of_num 64
            (num_of_bytelist(list_of_seq (mld_shake256_byte mlen m) 64))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mldsa_h; MLD_FIPS204_SHAKE256_BYTE] THEN
  MP_TAC(ISPEC `list_of_seq (shake256 (bytelist_of_num mlen m)) 64`
    BYTELIST_OF_NUM_OF_BYTELIST) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN SIMP_TAC[]);;

let MLD_RV32_SIGN_MU_INTERNAL = prove
 (`!p N (ext:int32) skl ml prel rndl.
      mldsa_sign_mu p N skl (rv32_mldsa_mu ext skl ml prel) rndl =
      if ext = word 0 then mldsa_sign_internal p N skl (APPEND prel ml) rndl
      else mldsa_sign_mu p N skl (mldsa_slice 0 64 ml) rndl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_mu; mldsa_sign_internal] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let MLD_RV32_PREHASH_OID_12 = prove
 (`mld_prehash_oid 12 = mldsa_oid 12`,
  REWRITE_TAC[mld_prehash_oid; mldsa_oid] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* For the FULL theorems of the pre-hash signing functions: when they reject
   their inputs, the import form gives mld_sign_mu of the secret key list
   (signing_prehash_common_spec.ml), and the condition of the rejection is
   that of the result. *)

let MLD_RV32_SIGN_MU_SEQ = prove
 (`!(skb:num->byte) n prelen pre mlen m.
      128 <= n
      ==> mld_sign_mu (\j. EL (64 + j) (list_of_seq skb n)) prelen pre mlen m =
          mld_sign_mu (\j. skb(64 + j)) prelen pre mlen m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SIGN_MU_CONG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC EL_LIST_OF_SEQ THEN
  ASM_ARITH_TAC);;

let MLD_RV32_PH_ERR = prove
 (`!h ctxlen phlen.
      (h = 0 \/ mld_domain_separation_prefix_length h ctxlen phlen = 0) <=>
      ~mld_prehash_valid h phlen \/ 255 < ctxlen`,
  REWRITE_TAC[MLD_RV32_PREFIX_LEN_EQ_0; mld_prehash_valid] THEN ARITH_TAC);;
