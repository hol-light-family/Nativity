(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_spec.ml";;
needs "mlkem/lib/mlkem_native_fips203_terminates.ml";;
needs "mlkem/riscv/clang21_O2/proofs/check_pk.ml";;

(* In the larger variants, the fourth destination of one noise primitive
   is optional. Compute that pointer from the two realigned stack frames.
   A zero fourth argument deliberately supplied by K3's first call is
   outside this predicate. *)

let enc_noise_lane = new_definition
 `enc_noise_lane (sp:int32) outer inner offset =
    let b = word_and (word_sub sp (word outer)) (word 4294967264) in
    let w = word_and (word_sub b (word inner)) (word 4294967264) in
    word_add w (word offset)`;;

let enc_noise_nonnull = new_definition
 `enc_noise_nonnull k (sp:int32) <=>
     (k = 3 ==> ~(enc_noise_lane sp 2784 13184 800 = word 0)) /\
     (k = 4 ==> ~(enc_noise_lane sp 3680 19072 10272 = word 0) /\
                 ~(enc_noise_lane sp 3680 19072 6176 = word 0))`;;

(* Take the two complete antecedents from the loaded caller statements.
   buf is both the deterministic callee's incoming SP and its coins
   pointer. The PC-relative return address is that of the call in enc.
   Include a valid key and termination, so this is the encryption path.
   Each result is an existential statement about the static premises. *)

let ENC_DERAND_NULL_DOMAIN_RULE random_stmt derand_stmt k outer inner offset =
  let ret = if k = 3 then 0xce30 else 0x4828 in
  let side tm = fst(dest_imp(snd(strip_forall(snd(dest_exists tm))))) in
  let random = side(rand(snd(strip_forall random_stmt))) in
  let pred = rand(snd(strip_forall derand_stmt)) in
  let args = snd(strip_comb pred) in
  let det = side(rhs(concl(REWR_CONV rv32_enc_derand_full_contract_unguarded pred))) in
  let pkbytes = dest_small_numeral(el 3 args) in
  let mkaddr n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let det = vsubst [`buf:int32`,`sp:int32`; `buf:int32`,`coins:int32`;
             vsubst [mk_small_numeral ret,`off:num`] `word(pc+off):int32`,`ra:int32`] det in
  let random = vsubst [el 5 args,`depth:num`] random in
  let lane = vsubst (map (fun (n,v) -> mk_small_numeral n,v)
    [outer,`outer:num`;inner,`inner:num`;offset,`off:num`])
    `enc_noise_lane buf outer inner off = word 0` in
  let valid = list_mk_comb(`mlkem_ek_check`,[hd args;`ek:byte list`]) in
  let terms = list_mk_conj[random;det;valid;lane] in
  let incoming = outer + inner - offset in
  let bindings =
    [`ct:int32`,mkaddr 0x20000; `ss:int32`,mkaddr 0x21000; `pk:int32`,mkaddr 0x22000;
     `pc:num`,mk_small_numeral 0x40000; `stackpointer:int32`,mkaddr(incoming+64);
     `buf:int32`,mkaddr incoming; `ra:int32`,mkaddr 0x3000c;
     `ea:int32`,mkaddr 0x30000; `el:num`,mk_small_numeral 4096;
     `mf:int32`,mkaddr 0x30000; `mc:int32`,mkaddr 0x30004; `mr:int32`,mkaddr 0x30008;
     `m:byte list`,`bytelist_of_num 32 0`; `ek:byte list`,vsubst [mk_small_numeral pkbytes,`n:num`] `bytelist_of_num n 0`] in
  let vs = frees terms in
  prove(list_mk_exists(vs,terms),
    MAP_EVERY (fun v -> EXISTS_TAC (assoc v bindings)) vs THEN
    REWRITE_TAC[MLKEM_SAMPLENTT_TERMINATES_SLICE; enc_noise_lane; LET_DEF;LET_END_DEF;
                mlkem768;mlkem1024;MLKEM_EK_CHECK; LENGTH_BYTELIST_OF_NUM; NUM_OF_BYTELIST_OF_NUM;
                MOD_0; DIV_0; PAIRWISE; ALL; ALLPAIRS; nonoverlapping; ALIGNED_WORD; DIMINDEX_32] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN CONV_TAC NUM_REDUCE_CONV);;

let ENC_DERAND_K3_NULL_DOMAIN = assuming_proofs (fun () -> ENC_DERAND_NULL_DOMAIN_RULE
  (MLKEM_RANDOM_ENC_UNGUARDED_STMT 768 3 1184 1088)
  MLKEM_NATIVE_ENC_DERAND_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_UNGUARDED_STMT 3 2784 13184 800);;
let ENC_DERAND_K4_Y3_NULL_DOMAIN = assuming_proofs (fun () -> ENC_DERAND_NULL_DOMAIN_RULE
  (MLKEM_RANDOM_ENC_UNGUARDED_STMT 1024 4 1568 1568)
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_UNGUARDED_STMT 4 3680 19072 10272);;
let ENC_DERAND_K4_E3_NULL_DOMAIN = assuming_proofs (fun () -> ENC_DERAND_NULL_DOMAIN_RULE
  (MLKEM_RANDOM_ENC_UNGUARDED_STMT 1024 4 1568 1568)
  MLKEM_NATIVE_ENC_DERAND_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_UNGUARDED_STMT 4 3680 19072 6176);;

(* The K3 e2 lane contributes to v, compressed to four bits. The K4
   e1[3] lane contributes to u[3], compressed to eleven bits. In each
   case the adjacent inputs straddle a rounding boundary. *)

let ENC_NOISE_FIELD_SENSITIVE_STMT =
 `~(mlkem_compress 4 (&104) = mlkem_compress 4 (&104 + &1)) /\
   ~(mlkem_compress 11 (&0) = mlkem_compress 11 (&0 + &1)) /\
   ~(mlkem_compress 5 (&52) = mlkem_compress 5 (&52 + &1))`;;

let ENC_NOISE_FIELD_SENSITIVE = assume_spec ENC_NOISE_FIELD_SENSITIVE_STMT;;

(* If address zero is outside the full writable frame, no interior byte
   address is zero. Both SP alignments allowed by the RV32 ABI are covered. *)

let ENC_NOISE_INTERIOR_NONZERO_STMT =
 `!a:int32 n i. nonoverlapping (word 0,1) (a,n) /\ i < n ==>
                 ~(word_add a (word i) = word 0)`;;

let ENC_NOISE_INTERIOR_NONZERO = assume_spec ENC_NOISE_INTERIOR_NONZERO_STMT;;

let ENC_NOISE_NONNULL_RULE k depth outer inner offsets =
  let num = mk_small_numeral in
  let at = vsubst [num k,`k:num`;num depth,`depth:num`] in
  let address offset =
    let gap = depth-outer-inner+offset in
    let addr = vsubst (map (fun (i,v) -> num i,v)
       [depth,`depth:num`;outer,`outer:num`;inner,`inner:num`;offset,`off:num`;
        gap,`gap:num`;gap-16,`lo:num`]) in
    prove(addr `!base:int32. aligned 16 base ==>
       enc_noise_lane (word_add base (word depth)) outer inner off =
       word_add base (word(if aligned 32 base then lo else gap))`,
      REWRITE_TAC[CHECKPK_ALIGNED_16_32; enc_noise_lane; LET_DEF;LET_END_DEF] THEN
      GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
      W(fun (_,w) -> ACCEPT_TAC(BITBLAST_RULE w))) in
  let addresses = map address offsets in
  prove(at `!sp:int32. aligned 16 sp /\ nonoverlapping (word 0,1) (word_sub sp (word depth),depth)
                       ==> enc_noise_nonnull k sp`,
    WORD_FORALL_OFFSET_TAC depth THEN X_GEN_TAC `base:int32` THEN STRIP_TAC THEN
    SUBGOAL_THEN `aligned 16 (base:int32)` ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC(enc_noise_nonnull::addresses) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC ENC_NOISE_INTERIOR_NONZERO THEN
    EXISTS_TAC (num depth) THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

let ENC_DERAND_K3_NONNULL = assuming_proofs (fun () -> ENC_NOISE_NONNULL_RULE 3 19632 2784 13184 [800]);;
let ENC_DERAND_K4_NONNULL = assuming_proofs (fun () -> ENC_NOISE_NONNULL_RULE 4 26096 3680 19072 [10272;6176]);;

(* Compare the actual encoded fields, not just the rounded integers. Keep
   every other digit arbitrary but identical on the two sides. *)

let ENC_NOISE_ENCODED_FIELD_RULE d n i x =
  let at = vsubst (map (fun (a,v) -> mk_small_numeral a,v)
                     [d,`d:num`;n,`n:num`;i,`i:num`;x,`x:num`]) in
  prove(at `!rest:num->int.
    ~(mlkem_encode d n (\j. if j = i then mlkem_compress d (&x) else rest j) =
      mlkem_encode d n (\j. if j = i then mlkem_compress d (&x + &1) else rest j))`,
    GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM (at `\b. mlkem_decode d b i`)) THEN
    REWRITE_TAC[] THEN SIMP_TAC[MLKEM_DECODE_ENCODE; ARITH_RULE(at `i < n`);
      NUMBER_RULE(at `8 divides (d*n)`)] THEN
    REWRITE_TAC[mlkem_compress;mlkem_round] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let ENC_K3_E2_ENCODED_V = assuming_proofs (fun () -> ENC_NOISE_ENCODED_FIELD_RULE 4 256 0 104);;
let ENC_K4_E3_ENCODED_U = assuming_proofs (fun () -> ENC_NOISE_ENCODED_FIELD_RULE 11 1024 768 0);;
let ENC_K4_Y3_ENCODED_V = assuming_proofs (fun () -> ENC_NOISE_ENCODED_FIELD_RULE 5 256 0 52);;

let ENC_K4_LAST_DOT_STMT =
 `!y. (!j. j < 4 ==> y j IN ring_carrier mlkem_rq) ==>
        mlkem_dot 4 (\j. if j = 3 then ring_1 mlkem_rq else ring_0 mlkem_rq) y = y 3`;;

let ENC_K4_LAST_DOT = assume_spec ENC_K4_LAST_DOT_STMT;;
