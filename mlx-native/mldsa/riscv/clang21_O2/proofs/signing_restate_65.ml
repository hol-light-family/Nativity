(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas for the restatement of the signing functions of ML-DSA-65 in the   *)
(* form of the AArch64 builds: the functions of the result for the secret    *)
(* key list_of_seq skb 4032 of the import form, and the lists of lemmas for  *)
(* the postconditions (MLD_RV32_SIGN_POST_TAC). The lemmas that do not       *)
(* depend on the parameter set are in signing_restate.ml.                    *)
(* ========================================================================= *)

needs "mldsa/riscv/clang21_O2/proofs/signing_restate.ml";;
needs "mldsa/riscv/clang21_O2/proofs/signing_native_65_87.ml";;

let MLD_RV32_SK_65 = prove
 (`!skb:num->byte.
      !mu rnd.
        (mld_sign_ok_65 (\i. EL i (list_of_seq skb 4032)) mu rnd <=>
         mld_sign_ok_65 skb mu rnd) /\
        mld_sign_sig_65 (\i. EL i (list_of_seq skb 4032)) mu rnd =
        mld_sign_sig_65 skb mu rnd /\
        mld_sign_declass_65 (\i. EL i (list_of_seq skb 4032)) mu rnd =
        mld_sign_declass_65 skb mu rnd /\
        (mld_sign_terminates_65 (\i. EL i (list_of_seq skb 4032)) mu rnd <=>
         mld_sign_terminates_65 skb mu rnd)`,
  GEN_TAC THEN MATCH_MP_TAC MLD_SIGN_SK_CONG_65 THEN
  SIMP_TAC[EL_LIST_OF_SEQ]);;

let MLD_RV32_NATIVE_MU_65 = prove
 (`!skb mul rndl.
     rv32_mldsa_native_sign_mu mld_sign_ok_65 mld_sign_sig_65 3309
       (list_of_seq skb 4032) mul rndl =
     if mld_sign_ok_65 skb (num_of_bytelist mul) (num_of_bytelist rndl)
     then MLDSA_Sign_Success
           (list_of_seq (mld_sign_sig_65 skb (num_of_bytelist mul)
                                         (num_of_bytelist rndl)) 3309)
     else MLDSA_Sign_Error_OutOfAttempts`,
  REWRITE_TAC[rv32_mldsa_native_sign_mu] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[MLD_RV32_SK_65]);;

let MLD_RV32_SIGN65_LEMMAS =
  [MLD_RV32_NATIVE_MU_65; MLD_RV32_SK_65; MLD_RV32_SIGN_MU;
   MLD_RV32_SIGN_MU_PURE; MLD_RV32_SIGN_MU_PURE_LENGTH;
   MLD_RV32_SIGN_MU_LISTS; MLD_RV32_SK_RHO;
   MLD_RV32_BYTELIST_INV_32_64; LENGTH_BYTELIST_OF_NUM; LENGTH_LIST_OF_SEQ;
   rv32_mldsa_native_pure; rv32_mldsa_native_prehash;
   MLD_RV32_PREHASH_APPEND; MLD_RV32_MLDSA_H_BYTELIST;
   LENGTH_MLD_DOMAIN_SEPARATION_PREFIX; MLD_RV32_PREFIX_LEN_EQ_0;
   MLD_RV32_VALID_NZ; MLD_RV32_VALID_12_64; CONJUNCT1 LENGTH;
   CONJUNCT1 num_of_bytelist;
   ARITH_RULE `32 <= 4032 /\ 128 <= 4032 /\ (12 = 0 <=> F)`];;

let MLD_RV32_SIGN65_THS =
  [MLD_WRAP_SIGN_SIG_FAIL; MLD_RV32_RET_DISTINCT;
   MLD_RV32_NUM_OF_BYTELIST_LT_256; MLD_RV32_PREFIX_ERR; MLD_RV32_VALID_NZ;
   GSYM MLD_WRAP_SIGN_OK_DECLASS_65];;
