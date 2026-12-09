(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Signing reads only the first SKLEN bytes of the secret key.               *)
(*                                                                           *)
(* The signing model takes the secret key as a function sk:num->byte on all  *)
(* of num, but reads only its first SKLEN bytes (2560, 4032 and 4896 for     *)
(* ML-DSA-44, -65 and -87): rho, key, s1, s2 and t0. Likewise mld_sign_mu    *)
(* reads only the first 64 bytes of tr, and mld_sk_rho the first 32 bytes    *)
(* of sk. This file proves these facts as congruences: arguments that agree  *)
(* on those bytes give the same results. A theorem about the key             *)
(* (\i. EL i (list_of_seq skb SKLEN)), made from a list of bytes, thus       *)
(* carries over to the key skb.                                              *)
(*                                                                           *)
(* The model is ISA-independent, and so is this file. Like the model, it     *)
(* expects the common files of s2n-bignum that the base.ml of an ISA loads   *)
(* (common/misc.ml and those before it).                                     *)
(* ========================================================================= *)

needs "mldsa/model/mldsa_native_sign.ml";;

(* ------------------------------------------------------------------------- *)
(* Two tactics.                                                              *)
(*                                                                           *)
(* MLD_SK_ARITH_TAC proves a goal of linear arithmetic from the assumptions  *)
(* that are arithmetic (no quantifiers), with the terms x DIV n and x MOD n  *)
(* as atoms: what is known about them must be among the assumptions. This   *)
(* keeps ARITH_TAC away from the case splits of several DIV and MOD terms.   *)
(*                                                                           *)
(* MLD_SK_CONG_TAC ths proves s = t for terms that have the same structure   *)
(* except at leaves. At a leaf it uses an assumption or a theorem of ths     *)
(* such as !t. t < n ==> a t = b t, or the shape                             *)
(*   !a b c. (!t. t < n ==> a t = b t) /\ c < m ==> f a c = f b c,           *)
(* and proves the side conditions in turn by MLD_SK_CONG_TAC (for the        *)
(* quantified ones) and MLD_SK_ARITH_TAC.                                    *)
(* ------------------------------------------------------------------------- *)

let rec mld_sk_is_arith tm =
  if is_neg tm then mld_sk_is_arith (dest_neg tm)
  else if is_conj tm || is_disj tm || is_imp tm then
    mld_sk_is_arith (lhand tm) && mld_sk_is_arith (rand tm)
  else
    (is_binary "<" tm || is_binary "<=" tm ||
     (is_eq tm && type_of (lhand tm) = mk_type("num",[]))) &&
    not (can (find_term is_abs) tm);;

let rec mld_sk_size tm =
  match tm with
    Comb(s,t) -> mld_sk_size s + mld_sk_size t
  | Abs(_,t) -> 1 + mld_sk_size t
  | _ -> 1;;

let rec MLD_SK_GEN_DIVMOD_TAC : tactic =
  fun (_,w as g) ->
    match find_terms (fun t -> is_binary "DIV" t || is_binary "MOD" t) w with
      [] -> ALL_TAC g
    | tms ->
        let tm = end_itlist
          (fun s t -> if mld_sk_size s >= mld_sk_size t then s else t) tms in
        (SPEC_TAC(tm,genvar(type_of tm)) THEN MLD_SK_GEN_DIVMOD_TAC) g;;

let MLD_SK_ARITH_TAC : tactic =
  fun (asl,_ as g) ->
    let ths = filter (mld_sk_is_arith o concl) (map snd asl) in
    (MAP_EVERY MP_TAC ths THEN MLD_SK_GEN_DIVMOD_TAC THEN ARITH_TAC) g;;

let rec MLD_SK_CONG_TAC (ths:thm list) : tactic =
  fun (asl,_ as g) ->
    let imps = filter (can (dest_imp o snd o strip_forall o concl))
                      (map snd asl @ ths) in
    (REFL_TAC ORELSE
     FIRST (map (fun th -> MATCH_MP_TAC th THEN MLD_SK_SIDE_TAC ths)
                imps) ORELSE
     (MK_COMB_TAC THENL [MLD_SK_CONG_TAC ths; MLD_SK_CONG_TAC ths]) ORELSE
     (ABS_TAC THEN MLD_SK_CONG_TAC ths)) g

and MLD_SK_SIDE_TAC (ths:thm list) : tactic =
  fun g ->
    (REPEAT CONJ_TAC THEN
     (fun (_,w as g') ->
        if is_forall w then
          (REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
           MLD_SK_CONG_TAC ths) g'
        else MLD_SK_ARITH_TAC g')) g;;

(* ------------------------------------------------------------------------- *)
(* Byte strings as numbers: rho, the key (in rho'') and mu.                  *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_LIST_OF_SEQ_CONG = prove
 (`!(f:num->A) g n.
        (!i. i < n ==> f i = g i) ==> list_of_seq f n = list_of_seq g n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LIST_EQ; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let MLD_SK_RHO_CONG = prove
 (`!sk1 sk2:num->byte.
        (!j. j < 32 ==> sk1 j = sk2 j) ==> mld_sk_rho sk1 = mld_sk_rho sk2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sk_rho] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MLD_SK_LIST_OF_SEQ_CONG THEN ASM_REWRITE_TAC[]);;

let MLD_SIGN_MU_CONG = prove
 (`!tr1 tr2:num->byte prelen pre mlen m.
        (!j. j < 64 ==> tr1 j = tr2 j)
        ==> mld_sign_mu tr1 prelen pre mlen m =
            mld_sign_mu tr2 prelen pre mlen m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sign_mu] THEN
  SUBGOAL_THEN `list_of_seq (tr1:num->byte) 64 = list_of_seq tr2 64`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MLD_SK_LIST_OF_SEQ_CONG THEN ASM_REWRITE_TAC[]);;

let MLD_SK_RHOPRIME_CONG = prove
 (`!key1 key2:num->byte.
        (!j. j < 32 ==> key1 j = key2 j)
        ==> mld_sign_rhoprime key1 = mld_sign_rhoprime key2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; mld_sign_rhoprime] THEN
  SUBGOAL_THEN `list_of_seq (key1:num->byte) 32 = list_of_seq key2 32`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MLD_SK_LIST_OF_SEQ_CONG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The unpacking of s1, s2 and t0 reads only the bytes of its polynomial,    *)
(* and the packing of z only the coefficients of its polynomial.             *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_POLYETA_UNPACK_2_CONG = prove
 (`!a b c. (!t. t < 96 ==> a t = b t) /\ c < 256
           ==> mld_polyeta_unpack_2 a c = mld_polyeta_unpack_2 b c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c DIV 8 < 32` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[mld_polyeta_unpack_2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC []);;

let MLD_SK_POLYETA_UNPACK_4_CONG = prove
 (`!a b c. (!t. t < 128 ==> a t = b t) /\ c < 256
           ==> mld_polyeta_unpack_4 a c = mld_polyeta_unpack_4 b c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c DIV 2 < 128` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[mld_polyeta_unpack_4] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC []);;

let MLD_SK_POLYT0_UNPACK_CONG = prove
 (`!a b c. (!t. t < 416 ==> a t = b t) /\ c < 256
           ==> mld_polyt0_unpack a c = mld_polyt0_unpack b c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c DIV 8 < 32` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[mld_polyt0_unpack] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC []);;

let MLD_SK_POLYZ_PACK_17_CONG = prove
 (`!a b m. (!c. c < 256 ==> a c = b c) /\ m < 576
           ==> mld_polyz_pack_17 a m = mld_polyz_pack_17 b m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m DIV 9 < 64` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[mld_polyz_pack_17] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC []);;

let MLD_SK_POLYZ_PACK_19_CONG = prove
 (`!a b m. (!c. c < 256 ==> a c = b c) /\ m < 640
           ==> mld_polyz_pack_19 a m = mld_polyz_pack_19 b m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m DIV 5 < 128` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[mld_polyz_pack_19] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC []);;

(* ------------------------------------------------------------------------- *)
(* The NTT and the inverse NTT of a polynomial read only its 256             *)
(* coefficients: each butterfly of a layer stays within its block.           *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_NTT_BLOCK_CONG = prove
 (`!zeta start len r1 r2 i.
        start + 2 * len <= 256 /\ (!t. t < 256 ==> r1 t = r2 t) /\ i < 256
        ==> mld_ntt_block zeta start len r1 i =
            mld_ntt_block zeta start len r2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_ntt_block] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN MLD_SK_CONG_TAC []);;

let MLD_SK_NTT_BLOCKS_CONG = prove
 (`!l b r1 r2 i.
        2 * 2 EXP (7 - l) * b <= 256 /\ (!t. t < 256 ==> r1 t = r2 t) /\
        i < 256
        ==> mld_ntt_blocks l b r1 i = mld_ntt_blocks l b r2 i`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[mld_ntt_blocks] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_NTT_BLOCK_CONG THEN
  SUBGOAL_THEN `2 * 2 EXP (7 - l) * b + 2 * 2 EXP (7 - l) <= 256`
   ASSUME_TAC THENL
   [UNDISCH_TAC `2 * 2 EXP (7 - l) * SUC b <= 256` THEN
    SPEC_TAC(`2 EXP (7 - l)`,`e:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `2 * 2 EXP (7 - l) * b + 2 * 2 EXP (7 - l) <= 256` THEN
  SPEC_TAC(`2 EXP (7 - l)`,`e:num`) THEN ARITH_TAC);;

let MLD_SK_NTT_LAYERS_CONG = prove
 (`!n r1 r2 i.
        n <= 8 /\ (!t. t < 256 ==> r1 t = r2 t) /\ i < 256
        ==> mld_ntt_layers n r1 i = mld_ntt_layers n r2 i`,
  INDUCT_TAC THEN REWRITE_TAC[mld_ntt_layers] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_NTT_BLOCKS_CONG THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `SUC n <= 8` THEN
    REWRITE_TAC[ARITH_RULE
     `SUC n <= 8 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/
                     n = 6 \/ n = 7`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC n <= 8` THEN ARITH_TAC]);;

let MLD_SK_POLY_NTT_CONG = prove
 (`!a b c. (!t. t < 256 ==> a t = b t) /\ c < 256
           ==> mld_poly_ntt a c = mld_poly_ntt b c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_poly_ntt] THEN
  MATCH_MP_TAC MLD_SK_NTT_LAYERS_CONG THEN ASM_REWRITE_TAC[LE_REFL]);;

let MLD_SK_INVNTT_BLOCK_CONG = prove
 (`!zeta start len r1 r2 i.
        start + 2 * len <= 256 /\ (!t. t < 256 ==> r1 t = r2 t) /\ i < 256
        ==> mld_invntt_block zeta start len r1 i =
            mld_invntt_block zeta start len r2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_invntt_block] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN MLD_SK_CONG_TAC []);;

let MLD_SK_INVNTT_BLOCKS_CONG = prove
 (`!m b r1 r2 i.
        2 * 2 EXP (8 - m) * b <= 256 /\ (!t. t < 256 ==> r1 t = r2 t) /\
        i < 256
        ==> mld_invntt_blocks m b r1 i = mld_invntt_blocks m b r2 i`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[mld_invntt_blocks] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_INVNTT_BLOCK_CONG THEN
  SUBGOAL_THEN `2 * 2 EXP (8 - m) * b + 2 * 2 EXP (8 - m) <= 256`
   ASSUME_TAC THENL
   [UNDISCH_TAC `2 * 2 EXP (8 - m) * SUC b <= 256` THEN
    SPEC_TAC(`2 EXP (8 - m)`,`e:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `2 * 2 EXP (8 - m) * b + 2 * 2 EXP (8 - m) <= 256` THEN
  SPEC_TAC(`2 EXP (8 - m)`,`e:num`) THEN ARITH_TAC);;

let MLD_SK_INVNTT_LAYERS_CONG = prove
 (`!n r1 r2 i.
        n <= 8 /\ (!t. t < 256 ==> r1 t = r2 t) /\ i < 256
        ==> mld_invntt_layers n r1 i = mld_invntt_layers n r2 i`,
  INDUCT_TAC THEN REWRITE_TAC[mld_invntt_layers] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_INVNTT_BLOCKS_CONG THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `SUC n <= 8` THEN
    REWRITE_TAC[ARITH_RULE
     `SUC n <= 8 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/
                     n = 6 \/ n = 7`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC n <= 8` THEN ARITH_TAC]);;

let MLD_SK_POLY_INVNTT_TOMONT_CONG = prove
 (`!a b c. (!t. t < 256 ==> a t = b t) /\ c < 256
           ==> mld_poly_invntt_tomont a c = mld_poly_invntt_tomont b c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_poly_invntt_tomont] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MLD_SK_INVNTT_LAYERS_CONG THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Vectors of n polynomials, coefficients 256 * j + c for j < n, c < 256.    *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_MUL_ADD_LT = prove
 (`!p q n t. q < n /\ t < p ==> p * q + t < p * n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `q + 1`; `n:num`] LE_MULT_LCANCEL) THEN
  ASM_REWRITE_TAC[ARITH_RULE `q + 1 <= n <=> q < n`] THEN
  ASM_ARITH_TAC);;

let MLD_SK_POLYVEC_MAP_CONG = prove
 (`!f n x1 x2 i.
        (!a b c. (!t. t < 256 ==> a t = b t) /\ c < 256 ==> f a c = f b c) /\
        (!t. t < 256 * n ==> x1 t = x2 t) /\ i < 256 * n
        ==> mld_polyvec_map f x1 i = mld_polyvec_map f x2 i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mld_polyvec_map; mld_polyvec; mld_poly_of] THEN BETA_TAC THEN
  SUBGOAL_THEN `i DIV 256 < n /\ i MOD 256 < 256` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
  MLD_SK_CONG_TAC []);;

let MLD_SK_POLYVEC_UNPACK_CONG = prove
 (`!p f n b1 b2 i.
        (!a b c. (!t. t < p ==> a t = b t) /\ c < 256 ==> f a c = f b c) /\
        (!t. t < p * n ==> b1 t = b2 t) /\ i < 256 * n
        ==> mld_polyvec_unpack p f b1 i = mld_polyvec_unpack p f b2 i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mld_polyvec_unpack; mld_polyvec] THEN BETA_TAC THEN
  SUBGOAL_THEN `i DIV 256 < n /\ i MOD 256 < 256` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC MLD_SK_MUL_ADD_LT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s1, s2 and t0 of the secret key.                                          *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_S1_CONG = prove
 (`!unpack p l sk1 sk2 i.
        (!a b c. (!t. t < p ==> a t = b t) /\ c < 256
                 ==> unpack a c = unpack b c) /\
        (!j. j < 128 + p * l ==> sk1 j = sk2 j) /\ i < 256 * l
        ==> mld_sk_s1 unpack p sk1 i = mld_sk_s1 unpack p sk2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sk_s1] THEN
  MATCH_MP_TAC MLD_SK_POLYVEC_UNPACK_CONG THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC);;

let MLD_SK_S2_CONG = prove
 (`!unpack p l k sk1 sk2 i.
        (!a b c. (!t. t < p ==> a t = b t) /\ c < 256
                 ==> unpack a c = unpack b c) /\
        (!j. j < 128 + l * p + p * k ==> sk1 j = sk2 j) /\ i < 256 * k
        ==> mld_sk_s2 l unpack p sk1 i = mld_sk_s2 l unpack p sk2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sk_s2] THEN
  MATCH_MP_TAC MLD_SK_POLYVEC_UNPACK_CONG THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC);;

let MLD_SK_T0_CONG = prove
 (`!k l p sk1 sk2 i.
        (!j. j < 128 + (l + k) * p + 416 * k ==> sk1 j = sk2 j) /\
        i < 256 * k
        ==> mld_sk_t0 k l p sk1 i = mld_sk_t0 k l p sk2 i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_sk_t0] THEN
  MATCH_MP_TAC MLD_SK_POLYVEC_UNPACK_CONG THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[MLD_SK_POLYT0_UNPACK_CONG] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One attempt, for s1, s2 and t0 in the NTT domain that agree on their      *)
(* l, k and k polynomials. The coefficients that differ are never read.      *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_POLY_CHKNORM_CONG = prove
 (`!a b bnd. (!c. c < 256 ==> a c = b c)
             ==> mld_poly_chknorm a bnd = mld_poly_chknorm b bnd`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mld_poly_chknorm] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  ASM_CASES_TAC `i < 256` THEN ASM_SIMP_TAC[]);;

let MLD_SK_SIGN_Z_CONG = prove
 (`!l s1hat1 s1hat2 cphat y i c.
        (!t. t < 256 * l ==> s1hat1 t = s1hat2 t) /\ i < l /\ c < 256
        ==> mld_sign_z s1hat1 cphat y i c = mld_sign_z s1hat2 cphat y i c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mld_sign_z; mld_poly_reduce; mld_poly_add;
              mld_poly_pointwise_montgomery; mld_poly_of] THEN
  BETA_TAC THEN MLD_SK_CONG_TAC [MLD_SK_POLY_INVNTT_TOMONT_CONG]);;

let MLD_SK_SIGN_R0_CONG = prove
 (`!k dlo w s2hat1 s2hat2 cphat j c.
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\ j < k /\ c < 256
        ==> mld_sign_r0 dlo w s2hat1 cphat j c =
            mld_sign_r0 dlo w s2hat2 cphat j c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mld_sign_r0; mld_poly_reduce; mld_poly_sub;
              mld_poly_pointwise_montgomery; mld_poly_of] THEN
  BETA_TAC THEN MLD_SK_CONG_TAC [MLD_SK_POLY_INVNTT_TOMONT_CONG]);;

let MLD_SK_SIGN_CT0_CONG = prove
 (`!k t0hat1 t0hat2 cphat j c.
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t) /\ j < k /\ c < 256
        ==> mld_sign_ct0 t0hat1 cphat j c = mld_sign_ct0 t0hat2 cphat j c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[mld_sign_ct0; mld_poly_reduce;
              mld_poly_pointwise_montgomery; mld_poly_of] THEN
  BETA_TAC THEN MLD_SK_CONG_TAC [MLD_SK_POLY_INVNTT_TOMONT_CONG]);;

let MLD_SK_SIGN_HINT_X_CONG = prove
 (`!k s2hat1 s2hat2 t0hat1 t0hat2.
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t)
        ==> !dlo w cphat.
              mld_sign_hint_x k dlo w s2hat1 t0hat1 cphat =
              mld_sign_hint_x k dlo w s2hat2 t0hat2 cphat`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; mld_sign_hint_x] THEN
  X_GEN_TAC `i:num` THEN BETA_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[mld_poly_add] THEN
  SUBGOAL_THEN `i DIV 256 < k /\ i MOD 256 < 256` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC MLD_SK_SIGN_R0_CONG; MATCH_MP_TAC MLD_SK_SIGN_CT0_CONG] THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let MLD_SK_GUARD_CONG = prove
 (`!n p q. (!i. i < n ==> (p i <=> q i))
           ==> (\i. i < n /\ p i) = (\i. i < n /\ q i)`,
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let MLD_SK_SIGN_REJ_CONG = prove
 (`!k l s1hat1 s1hat2 s2hat1 s2hat2 t0hat1 t0hat2.
        (!t. t < 256 * l ==> s1hat1 t = s1hat2 t) /\
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t)
        ==> !bndz bndw bndh omega mkhint dlo w cphat y x w1.
              mld_sign_rej k l bndz bndw bndh omega mkhint
               (mld_sign_z s1hat1 cphat y) (mld_sign_r0 dlo w s2hat1 cphat)
               (mld_sign_ct0 t0hat1 cphat) x w1 =
              mld_sign_rej k l bndz bndw bndh omega mkhint
               (mld_sign_z s1hat2 cphat y) (mld_sign_r0 dlo w s2hat2 cphat)
               (mld_sign_ct0 t0hat2 cphat) x w1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!i b. i < l
          ==> mld_poly_chknorm (mld_sign_z s1hat1 cphat y i) b =
              mld_poly_chknorm (mld_sign_z s1hat2 cphat y i) b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_POLY_CHKNORM_CONG THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_SIGN_Z_CONG THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j b. j < 2 * k
          ==> mld_poly_chknorm
               (if EVEN j then mld_sign_r0 dlo w s2hat1 cphat (j DIV 2)
                else mld_sign_ct0 t0hat1 cphat (j DIV 2)) b =
              mld_poly_chknorm
               (if EVEN j then mld_sign_r0 dlo w s2hat2 cphat (j DIV 2)
                else mld_sign_ct0 t0hat2 cphat (j DIV 2)) b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLD_SK_POLY_CHKNORM_CONG THEN
    SUBGOAL_THEN `j DIV 2 < k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MATCH_MP_TAC MLD_SK_SIGN_R0_CONG; MATCH_MP_TAC MLD_SK_SIGN_CT0_CONG] THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mld_sign_rej] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MLD_SK_CONG_TAC [MLD_SK_GUARD_CONG]);;

let MLD_SK_SIGN_ATTEMPT_REJ_CONG = prove
 (`!k l s1hat1 s1hat2 s2hat1 s2hat2 t0hat1 t0hat2.
        (!t. t < 256 * l ==> s1hat1 t = s1hat2 t) /\
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t)
        ==> !ctlen tau g1 bndz bndw bndh w1enc w1p dlo mkhint omega a mu
             rhoprime.
              mld_sign_attempt_rej k l ctlen tau g1 bndz bndw bndh w1enc w1p
               dlo mkhint omega a s1hat1 s2hat1 t0hat1 mu rhoprime =
              mld_sign_attempt_rej k l ctlen tau g1 bndz bndw bndh w1enc w1p
               dlo mkhint omega a s1hat2 s2hat2 t0hat2 mu rhoprime`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP MLD_SK_SIGN_REJ_CONG th) THEN
    ASSUME_TAC(MATCH_MP MLD_SK_SIGN_HINT_X_CONG (CONJUNCT2 th))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[mld_sign_attempt_rej] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]);;

let MLD_SK_SIGN_ATTEMPT_DECLASS_CONG = prove
 (`!k l s1hat1 s1hat2 s2hat1 s2hat2 t0hat1 t0hat2.
        (!t. t < 256 * l ==> s1hat1 t = s1hat2 t) /\
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t)
        ==> !ctlen tau g1 bndz bndw bndh w1enc w1p dlo mkhint omega a mu
             rhoprime.
              mld_sign_attempt_declass k l ctlen tau g1 bndz bndw bndh w1enc
               w1p dlo mkhint omega a s1hat1 s2hat1 t0hat1 mu rhoprime =
              mld_sign_attempt_declass k l ctlen tau g1 bndz bndw bndh w1enc
               w1p dlo mkhint omega a s1hat2 s2hat2 t0hat2 mu rhoprime`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP MLD_SK_SIGN_REJ_CONG th) THEN
    ASSUME_TAC(MATCH_MP MLD_SK_SIGN_HINT_X_CONG (CONJUNCT2 th))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[mld_sign_attempt_declass] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]);;

let MLD_SK_SIGN_ATTEMPT_SIG_CONG = prove
 (`!k l zpack zp s1hat1 s1hat2 s2hat1 s2hat2 t0hat1 t0hat2.
        (!a b m. (!c. c < 256 ==> a c = b c) /\ m < zp
                 ==> zpack a m = zpack b m) /\
        ~(zp = 0) /\
        (!t. t < 256 * l ==> s1hat1 t = s1hat2 t) /\
        (!t. t < 256 * k ==> s2hat1 t = s2hat2 t) /\
        (!t. t < 256 * k ==> t0hat1 t = t0hat2 t)
        ==> !ctlen tau g1 w1enc w1p dlo mkhint omega a mu rhoprime.
              mld_sign_attempt_sig k l ctlen tau g1 zpack zp w1enc w1p dlo
               mkhint omega a s1hat1 s2hat1 t0hat1 mu rhoprime =
              mld_sign_attempt_sig k l ctlen tau g1 zpack zp w1enc w1p dlo
               mkhint omega a s1hat2 s2hat2 t0hat2 mu rhoprime`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP MLD_SK_SIGN_HINT_X_CONG
                (CONJ (el 3 (CONJUNCTS th)) (el 4 (CONJUNCTS th))))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `kappa:num` THEN X_GEN_TAC `t:num` THEN
  REWRITE_TAC[mld_sign_attempt_sig] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mld_polyvec_pack] THEN BETA_TAC THEN
  SUBGOAL_THEN `(t - ctlen) DIV zp < l /\ (t - ctlen) MOD zp < zp`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ] THEN MLD_SK_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLD_POLY_OF_POLYVEC] THEN
  MATCH_MP_TAC MLD_SK_SIGN_Z_CONG THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The whole of signing, for any parameters whose unpacking of s1 and s2     *)
(* and packing of z read only their polynomial.                              *)
(* ------------------------------------------------------------------------- *)

let MLD_SK_SIGN_CONG = prove
 (`!k l unpack p ctlen tau g1 zpack zp bndz bndw bndh w1enc w1p dlo mkhint
    omega maxatt sk1 sk2.
        (!a b c. (!t. t < p ==> a t = b t) /\ c < 256
                 ==> unpack a c = unpack b c) /\
        (!a b m. (!c. c < 256 ==> a c = b c) /\ m < zp
                 ==> zpack a m = zpack b m) /\
        ~(zp = 0) /\
        (!j. j < 128 + (l + k) * p + 416 * k ==> sk1 j = sk2 j)
        ==> !mu rnd.
              (mld_sign_ok k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p
                dlo mkhint omega maxatt sk1 mu rnd <=>
               mld_sign_ok k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p
                dlo mkhint omega maxatt sk2 mu rnd) /\
              mld_sign_sig k l unpack p ctlen tau g1 zpack zp bndz bndw bndh
               w1enc w1p dlo mkhint omega maxatt sk1 mu rnd =
              mld_sign_sig k l unpack p ctlen tau g1 zpack zp bndz bndw bndh
               w1enc w1p dlo mkhint omega maxatt sk2 mu rnd /\
              mld_sign_declass k l unpack p ctlen tau g1 bndz bndw bndh w1enc
               w1p dlo mkhint omega maxatt sk1 mu rnd =
              mld_sign_declass k l unpack p ctlen tau g1 bndz bndw bndh w1enc
               w1p dlo mkhint omega maxatt sk2 mu rnd /\
              (mld_sign_terminates k l unpack p ctlen tau g1 bndz bndw bndh
                w1enc w1p dlo mkhint omega maxatt sk1 mu rnd <=>
               mld_sign_terminates k l unpack p ctlen tau g1 bndz bndw bndh
                w1enc w1p dlo mkhint omega maxatt sk2 mu rnd)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let zh = CONJUNCT1(CONJUNCT2 th)
    and nz = CONJUNCT1(CONJUNCT2(CONJUNCT2 th)) in
    STRIP_ASSUME_TAC th THEN
    SUBGOAL_THEN
     `(!i. i < 256 * l
           ==> mld_polyvec_map mld_poly_ntt (mld_sk_s1 unpack p sk1) i =
               mld_polyvec_map mld_poly_ntt (mld_sk_s1 unpack p sk2) i) /\
      (!i. i < 256 * k
           ==> mld_polyvec_map mld_poly_ntt (mld_sk_s2 l unpack p sk1) i =
               mld_polyvec_map mld_poly_ntt (mld_sk_s2 l unpack p sk2) i) /\
      (!i. i < 256 * k
           ==> mld_polyvec_map mld_poly_ntt (mld_sk_t0 k l p sk1) i =
               mld_polyvec_map mld_poly_ntt (mld_sk_t0 k l p sk2) i)`
    (fun ag ->
       let eta = CONV_RULE(TOP_DEPTH_CONV ETA_CONV) in
       ASSUME_TAC(eta(MATCH_MP MLD_SK_SIGN_ATTEMPT_REJ_CONG ag)) THEN
       ASSUME_TAC(eta(MATCH_MP MLD_SK_SIGN_ATTEMPT_DECLASS_CONG ag)) THEN
       ASSUME_TAC(eta(MATCH_MP MLD_SK_SIGN_ATTEMPT_SIG_CONG
                        (CONJ zh (CONJ nz ag)))))) THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLD_SK_POLYVEC_MAP_CONG THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rand(concl th)))) THEN
    ASM_REWRITE_TAC[MLD_SK_POLY_NTT_CONG] THEN REPEAT STRIP_TAC THEN
    FIRST [MATCH_MP_TAC MLD_SK_S1_CONG THEN EXISTS_TAC `l:num`;
           MATCH_MP_TAC MLD_SK_S2_CONG THEN EXISTS_TAC `k:num`;
           MATCH_MP_TAC MLD_SK_T0_CONG] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `mld_sk_rho sk1 = mld_sk_rho sk2` ASSUME_TAC THENL
   [MATCH_MP_TAC MLD_SK_RHO_CONG THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mld_sign_rhoprime (\j. sk1(32 + j)) = mld_sign_rhoprime (\j. sk2(32 + j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLD_SK_RHOPRIME_CONG THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN MLD_SK_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!mu rnd.
      mld_sign_rejn k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p dlo
       mkhint omega sk1 mu rnd =
      mld_sign_rejn k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p dlo
       mkhint omega sk2 mu rnd`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; mld_sign_rejn] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!mu rnd.
      (mld_sign_ok k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p dlo
        mkhint omega maxatt sk1 mu rnd <=>
       mld_sign_ok k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p dlo
        mkhint omega maxatt sk2 mu rnd) /\
      mld_sign_nattempts k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p
       dlo mkhint omega maxatt sk1 mu rnd =
      mld_sign_nattempts k l unpack p ctlen tau g1 bndz bndw bndh w1enc w1p
       dlo mkhint omega maxatt sk2 mu rnd`
  ASSUME_TAC THENL
   [REWRITE_TAC[mld_sign_ok; mld_sign_nattempts] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; mld_sign_sig; mld_sign_declass;
              mld_sign_terminates] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The three parameter sets.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLD_SIGN_SK_CONG_44 = prove
 (`!sk1 sk2:num->byte.
        (!j. j < 2560 ==> sk1 j = sk2 j)
        ==> !mu rnd.
              (mld_sign_ok_44 sk1 mu rnd <=> mld_sign_ok_44 sk2 mu rnd) /\
              mld_sign_sig_44 sk1 mu rnd = mld_sign_sig_44 sk2 mu rnd /\
              mld_sign_declass_44 sk1 mu rnd =
              mld_sign_declass_44 sk2 mu rnd /\
              (mld_sign_terminates_44 sk1 mu rnd <=>
               mld_sign_terminates_44 sk2 mu rnd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[mld_sign_ok_44; mld_sign_sig_44; mld_sign_declass_44;
              mld_sign_terminates_44] THEN
  MATCH_MP_TAC MLD_SK_SIGN_CONG THEN
  REWRITE_TAC[MLD_SK_POLYETA_UNPACK_2_CONG; MLD_SK_POLYZ_PACK_17_CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let MLD_SIGN_SK_CONG_65 = prove
 (`!sk1 sk2:num->byte.
        (!j. j < 4032 ==> sk1 j = sk2 j)
        ==> !mu rnd.
              (mld_sign_ok_65 sk1 mu rnd <=> mld_sign_ok_65 sk2 mu rnd) /\
              mld_sign_sig_65 sk1 mu rnd = mld_sign_sig_65 sk2 mu rnd /\
              mld_sign_declass_65 sk1 mu rnd =
              mld_sign_declass_65 sk2 mu rnd /\
              (mld_sign_terminates_65 sk1 mu rnd <=>
               mld_sign_terminates_65 sk2 mu rnd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[mld_sign_ok_65; mld_sign_sig_65; mld_sign_declass_65;
              mld_sign_terminates_65] THEN
  MATCH_MP_TAC MLD_SK_SIGN_CONG THEN
  REWRITE_TAC[MLD_SK_POLYETA_UNPACK_4_CONG; MLD_SK_POLYZ_PACK_19_CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let MLD_SIGN_SK_CONG_87 = prove
 (`!sk1 sk2:num->byte.
        (!j. j < 4896 ==> sk1 j = sk2 j)
        ==> !mu rnd.
              (mld_sign_ok_87 sk1 mu rnd <=> mld_sign_ok_87 sk2 mu rnd) /\
              mld_sign_sig_87 sk1 mu rnd = mld_sign_sig_87 sk2 mu rnd /\
              mld_sign_declass_87 sk1 mu rnd =
              mld_sign_declass_87 sk2 mu rnd /\
              (mld_sign_terminates_87 sk1 mu rnd <=>
               mld_sign_terminates_87 sk2 mu rnd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[mld_sign_ok_87; mld_sign_sig_87; mld_sign_declass_87;
              mld_sign_terminates_87] THEN
  MATCH_MP_TAC MLD_SK_SIGN_CONG THEN
  REWRITE_TAC[MLD_SK_POLYETA_UNPACK_2_CONG; MLD_SK_POLYZ_PACK_19_CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;
